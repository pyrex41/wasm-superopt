#!/usr/bin/env bash
# Learn new rewrite rules from real code.
#
#   scripts/learn.sh app.wasm [more.wasm ...]
#
# Each round:
#   1. bridge `targets`  - optimize the corpus with every rule known so far
#                          and list the expressions that are still there
#   2. bridge `propose`  - search for cheaper equivalents by enumeration
#      synth-rules.rkt   - ask Z3 for constants that make a shape equivalent
#   3. certify-rules.rkt - prove each candidate in Z3; drop the rest
#   4. append the proven rules to rules/learned.sexpr
# and stops when a round proves nothing new. Then the learned rules are
# written out as Shen (shen/learned.shen) and the whole rule base is
# type-checked by Shen.
#
# Environment: ROUNDS (3), TOP (200 targets per round), TIMEOUT_MS (5000 per
# Z3 query), DEPTH (1; 2 also tries two-operator shapes, much slower),
# BRIDGE (path to wasm-sexpr-bridge).
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
BRIDGE="${BRIDGE:-$ROOT/bridge/target/release/wasm-sexpr-bridge}"
ROUNDS="${ROUNDS:-3}"
TOP="${TOP:-200}"
TIMEOUT_MS="${TIMEOUT_MS:-5000}"
DEPTH="${DEPTH:-1}"
WORK="$ROOT/build/learn"
GENERIC="$ROOT/rules/generic.sexpr"
LEARNED="$ROOT/rules/learned.sexpr"

if [ "$#" -eq 0 ]; then
  echo "usage: scripts/learn.sh <corpus.wasm>..." >&2
  exit 1
fi
if [ ! -x "$BRIDGE" ]; then
  echo "error: $BRIDGE not found. Build it: (cd bridge && cargo build --release)" >&2
  exit 1
fi
mkdir -p "$WORK"
touch "$LEARNED"

for round in $(seq 1 "$ROUNDS"); do
  echo "== round $round ==" >&2
  "$BRIDGE" targets --rules "$GENERIC" --rules "$LEARNED" --top "$TOP" "$@" > "$WORK/targets.sexpr"
  "$BRIDGE" propose --rules "$GENERIC" --rules "$LEARNED" --top "$TOP" "$@" > "$WORK/candidates.sexpr"
  racket "$ROOT/rosette/synth-rules.rkt" --timeout "$TIMEOUT_MS" --depth "$DEPTH" \
    "$WORK/targets.sexpr" >> "$WORK/candidates.sexpr"

  racket "$ROOT/rosette/certify-rules.rkt" --keep-going --timeout "$TIMEOUT_MS" \
    --out "$WORK/certified.sexpr" "$WORK/candidates.sexpr" >&2

  # One rule per left-hand side (the name is a hash of it), and only new ones.
  awk 'FILENAME == ARGV[1] { if ($1 == "(rule") known[$2] = 1; next }
       $1 == "(rule" && !known[$2]++ { print }' "$LEARNED" "$WORK/certified.sexpr" > "$WORK/new.sexpr"
  new=$(wc -l < "$WORK/new.sexpr" | tr -d ' ')
  echo "round $round: $new new certified rules" >&2
  if [ "$new" -eq 0 ]; then
    break
  fi
  cat "$WORK/new.sexpr" >> "$LEARNED"
done

"$BRIDGE" to-shen "$LEARNED" > "$ROOT/shen/learned.shen"
echo "wrote rules/learned.sexpr and shen/learned.shen" >&2

# Shen is the gate on the rule base: every rule must be well typed.
if SHEN_OUT=$(cd "$ROOT" && printf '%s\n' \
    '(load "shen/rules.shen")' '(load "shen/learned.shen")' '(load "shen/learn.shen")' \
    '(wasm.check-all-rules)' | ./scripts/run-shen.sh 2>&1); then
  if echo "$SHEN_OUT" | grep -q "WASM-RULES-OK"; then
    echo "$SHEN_OUT" | grep "WASM-RULES-OK" >&2
  else
    echo "$SHEN_OUT" >&2
    echo "error: Shen did not accept the rule base" >&2
    exit 1
  fi
else
  echo "warning: could not run Shen (shen-jit not found?); rule base not type-checked" >&2
fi

echo "use them: $BRIDGE optimize in.wasm out.wasm --rules rules/generic.sexpr --rules rules/learned.sexpr" >&2
