(define wasm.rules
  -> [[rule mul-by-2 [[x i32]]
        [i32-mul [var x] [i32-const 2]]
        [i32-shl [var x] [i32-const 1]]]

      [rule mul-by-4 [[x i32]]
        [i32-mul [var x] [i32-const 4]]
        [i32-shl [var x] [i32-const 2]]]

      [rule add-zero [[x i32]]
        [i32-add [var x] [i32-const 0]]
        [var x]]

      [rule sub-zero [[x i32]]
        [i32-sub [var x] [i32-const 0]]
        [var x]]

      [rule sub-self [[x i32]]
        [i32-sub [var x] [var x]]
        [i32-const 0]]

      [rule xor-self [[x i32]]
        [i32-xor [var x] [var x]]
        [i32-const 0]]

      [rule and-zero [[x i32]]
        [i32-and [var x] [i32-const 0]]
        [i32-const 0]]

      [rule or-self [[x i32]]
        [i32-or [var x] [var x]]
        [var x]]])

\\ ---- Export to Rosette S-expr for Z3 Certification ----
(define wasm.emit-sexpr
  [var X] -> (str X)
  [Op A] -> (cn "(" (cn (str Op) (cn " " (cn (wasm.emit-sexpr A) ")"))))
  [Op A B] -> (cn "(" (cn (str Op) (cn " " (cn (wasm.emit-sexpr A) (cn " " (cn (wasm.emit-sexpr B) ")"))))))
  X -> (str X))

(define wasm.emit-params
  [] -> ""
  [[V T]] -> (cn "(" (cn (str V) (cn " " (cn (str T) ")"))))
  [[V T] | Rest] -> (cn "(" (cn (str V) (cn " " (cn (str T) (cn ") " (wasm.emit-params Rest)))))))

(define wasm.emit-rosette-rule
  [rule Name Params LHS RHS] ->
    (cn "(rule " (cn (str Name)
      (cn " (" (cn (wasm.emit-params Params)
      (cn ") " (cn (wasm.emit-sexpr LHS)
      (cn " " (cn (wasm.emit-sexpr RHS) ")")))))))))

(define wasm.export-rosette-rules-h
  [] -> ""
  [R | Rest] -> (cn (wasm.emit-rosette-rule R) (cn "c#10;" (wasm.export-rosette-rules-h Rest))))

(define wasm.export-rosette-rules
  -> (wasm.export-rosette-rules-h (wasm.rules)))

\\ ---- Export to egglog for Equality Saturation ----
(define wasm.emit-egglog-rule
  [rule Name _ LHS RHS] ->
    (cn "(rewrite " (cn (wasm.emit-sexpr LHS) (cn " " (cn (wasm.emit-sexpr RHS) (cn ") ; " (str Name)))))))

(define wasm.export-egglog-rules-h
  [] -> ""
  [R | Rest] -> (cn (wasm.emit-egglog-rule R) (cn "c#10;" (wasm.export-egglog-rules-h Rest))))

(define wasm.export-egglog-rules
  -> (wasm.export-egglog-rules-h (wasm.rules)))
