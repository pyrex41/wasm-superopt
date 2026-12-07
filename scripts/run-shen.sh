#!/usr/bin/env bash
set -euo pipefail

# Locate latest shen-jit binary (from env, sibling checkout, or PATH)
find_shen_jit() {
  if [ -n "${SHEN_JIT_BIN:-}" ] && [ -x "${SHEN_JIT_BIN}" ]; then
    echo "${SHEN_JIT_BIN}"
    return 0
  fi
  for candidate in \
    "$(dirname "$0")/../../shen-jit/build/shen-jit" \
    "$(dirname "$0")/../../shen-jit/build/runtime" \
    "$(command -v shen-jit 2>/dev/null || true)"; do
    if [ -n "$candidate" ] && [ -x "$candidate" ]; then
      echo "$candidate"
      return 0
    fi
  done
  echo "error: shen-jit binary not found. Set SHEN_JIT_BIN or build ../shen-jit (make deps && make)." >&2
  exit 1
}

SHEN_BIN="$(find_shen_jit)"
exec "$SHEN_BIN" "$@"
