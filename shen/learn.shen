\\ The Shen side of rule learning.
\\
\\ Load order:  rules.shen  learned.shen  learn.shen
\\
\\ rules.shen holds the hand-written rules, learned.shen the rules that
\\ scripts/learn.sh synthesized and Z3 certified. This file makes the two
\\ one rule base, and is its static gate: every rule must be well typed
\\ (both sides have the same Wasm value type under the rule's parameters)
\\ before it is exported to the certifier, to egglog, or to the bridge.

(tc -)

(define wasm.all-rules
  -> (append (wasm.rules) (wasm.learned-rules)))

\\ ---- Operator signatures: [OperandType ResultType], or [] if unknown ----

(define wasm.i32-binops
  -> [i32-add i32-sub i32-mul i32-div-s i32-div-u i32-rem-s i32-rem-u
      i32-and i32-or i32-xor i32-shl i32-shr-s i32-shr-u i32-rotl i32-rotr])

(define wasm.i64-binops
  -> [i64-add i64-sub i64-mul i64-div-s i64-div-u i64-rem-s i64-rem-u
      i64-and i64-or i64-xor i64-shl i64-shr-s i64-shr-u i64-rotl i64-rotr])

(define wasm.i32-compares
  -> [i32-eq i32-ne i32-lt-s i32-lt-u i32-gt-s i32-gt-u i32-le-s i32-le-u i32-ge-s i32-ge-u])

(define wasm.i64-compares
  -> [i64-eq i64-ne i64-lt-s i64-lt-u i64-gt-s i64-gt-u i64-le-s i64-le-u i64-ge-s i64-ge-u])

(define wasm.binop-sig
  Op -> [i32 i32] where (element? Op (wasm.i32-binops))
  Op -> [i64 i64] where (element? Op (wasm.i64-binops))
  Op -> [i32 i32] where (element? Op (wasm.i32-compares))
  Op -> [i64 i32] where (element? Op (wasm.i64-compares))
  _ -> [])

(define wasm.unop-sig
  Op -> [i32 i32] where (element? Op [i32-eqz i32-clz i32-ctz i32-popcnt i32-extend8-s i32-extend16-s])
  Op -> [i64 i64] where (element? Op [i64-clz i64-ctz i64-popcnt i64-extend8-s i64-extend16-s i64-extend32-s])
  i64-eqz -> [i64 i32]
  i32-wrap-i64 -> [i64 i32]
  i64-extend-i32-s -> [i32 i64]
  i64-extend-i32-u -> [i32 i64]
  _ -> [])

\\ ---- Typing expressions ----

(define wasm.lookup-type
  _ [] -> ill-typed
  X [[X T] | _] -> T
  X [_ | Rest] -> (wasm.lookup-type X Rest))

(define wasm.all-are?
  _ [] -> true
  T [T | Rest] -> (wasm.all-are? T Rest)
  _ _ -> false)

(define wasm.apply-sig
  [Operand Result] Actual -> Result where (wasm.all-are? Operand Actual)
  _ _ -> ill-typed)

(define wasm.select-type
  ill-typed _ _ -> ill-typed
  T T i32 -> T
  _ _ _ -> ill-typed)

\\ The type of an expression under Params ([[x i32] ...]), or ill-typed.
(define wasm.type-of
  [var X] Params -> (wasm.lookup-type X Params)
  [i32-const N] _ -> i32 where (number? N)
  [i64-const N] _ -> i64 where (number? N)
  [select A B C] Params -> (wasm.select-type (wasm.type-of A Params)
                                             (wasm.type-of B Params)
                                             (wasm.type-of C Params))
  [Op A] Params -> (wasm.apply-sig (wasm.unop-sig Op) [(wasm.type-of A Params)])
  [Op A B] Params -> (wasm.apply-sig (wasm.binop-sig Op)
                                     [(wasm.type-of A Params) (wasm.type-of B Params)])
  _ _ -> ill-typed)

(define wasm.rule-well-typed?
  [rule _ Params LHS RHS] -> (let T (wasm.type-of LHS Params)
                               (and (not (= T ill-typed))
                                    (= T (wasm.type-of RHS Params))))
  _ -> false)

(define wasm.ill-typed-rules
  [] -> []
  [[rule Name Params LHS RHS] | Rules] -> (wasm.ill-typed-rules Rules)
      where (wasm.rule-well-typed? [rule Name Params LHS RHS])
  [[rule Name | _] | Rules] -> [Name | (wasm.ill-typed-rules Rules)]
  [_ | Rules] -> [malformed-rule | (wasm.ill-typed-rules Rules)])

\\ Prints one line that scripts/learn.sh looks for.
(define wasm.check-all-rules
  -> (let Bad (wasm.ill-typed-rules (wasm.all-rules))
       (if (= Bad [])
           (do (output "WASM-RULES-OK ~A~%" (length (wasm.all-rules))) true)
           (do (output "WASM-RULES-ILL-TYPED ~A~%" Bad) false))))

\\ ---- Exports of the whole rule base ----

(define wasm.export-all-rosette-rules
  -> (wasm.export-rosette-rules-h (wasm.all-rules)))

(define wasm.export-all-egglog-rules
  -> (wasm.export-egglog-rules-h (wasm.all-rules)))
