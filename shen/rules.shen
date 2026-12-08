(define wasm.rules
  -> [[rule i32-mul-by-2 [[x i32]]
        [i32-mul [var x] [i32-const 2]]
        [i32-shl [var x] [i32-const 1]]]

      [rule i32-mul-by-4 [[x i32]]
        [i32-mul [var x] [i32-const 4]]
        [i32-shl [var x] [i32-const 2]]]

      [rule i32-mul-by-8 [[x i32]]
        [i32-mul [var x] [i32-const 8]]
        [i32-shl [var x] [i32-const 3]]]

      [rule i32-mul-by-16 [[x i32]]
        [i32-mul [var x] [i32-const 16]]
        [i32-shl [var x] [i32-const 4]]]

      [rule i32-mul-one [[x i32]]
        [i32-mul [var x] [i32-const 1]]
        [var x]]

      [rule i32-mul-zero [[x i32]]
        [i32-mul [var x] [i32-const 0]]
        [i32-const 0]]

      [rule i32-add-zero [[x i32]]
        [i32-add [var x] [i32-const 0]]
        [var x]]

      [rule i32-sub-zero [[x i32]]
        [i32-sub [var x] [i32-const 0]]
        [var x]]

      [rule i32-sub-self [[x i32]]
        [i32-sub [var x] [var x]]
        [i32-const 0]]

      [rule i32-xor-self [[x i32]]
        [i32-xor [var x] [var x]]
        [i32-const 0]]

      [rule i32-xor-zero [[x i32]]
        [i32-xor [var x] [i32-const 0]]
        [var x]]

      [rule i32-and-zero [[x i32]]
        [i32-and [var x] [i32-const 0]]
        [i32-const 0]]

      [rule i32-and-self [[x i32]]
        [i32-and [var x] [var x]]
        [var x]]

      [rule i32-and-ones [[x i32]]
        [i32-and [var x] [i32-const -1]]
        [var x]]

      [rule i32-or-self [[x i32]]
        [i32-or [var x] [var x]]
        [var x]]

      [rule i32-or-zero [[x i32]]
        [i32-or [var x] [i32-const 0]]
        [var x]]

      [rule i32-or-ones [[x i32]]
        [i32-or [var x] [i32-const -1]]
        [i32-const -1]]

      [rule i32-not-not [[x i32]]
        [i32-xor [i32-xor [var x] [i32-const -1]] [i32-const -1]]
        [var x]]

      [rule i32-shl-zero [[x i32]]
        [i32-shl [var x] [i32-const 0]]
        [var x]]

      [rule i32-shr-s-zero [[x i32]]
        [i32-shr-s [var x] [i32-const 0]]
        [var x]]

      [rule i32-shr-u-zero [[x i32]]
        [i32-shr-u [var x] [i32-const 0]]
        [var x]]

      [rule i32-rotl-zero [[x i32]]
        [i32-rotl [var x] [i32-const 0]]
        [var x]]

      [rule i32-rotr-zero [[x i32]]
        [i32-rotr [var x] [i32-const 0]]
        [var x]]

      [rule i32-div-u-one [[x i32]]
        [i32-div-u [var x] [i32-const 1]]
        [var x]]

      [rule i32-div-s-one [[x i32]]
        [i32-div-s [var x] [i32-const 1]]
        [var x]]

      [rule i32-div-u-by-2 [[x i32]]
        [i32-div-u [var x] [i32-const 2]]
        [i32-shr-u [var x] [i32-const 1]]]

      [rule i32-div-u-by-4 [[x i32]]
        [i32-div-u [var x] [i32-const 4]]
        [i32-shr-u [var x] [i32-const 2]]]

      [rule i32-div-u-by-8 [[x i32]]
        [i32-div-u [var x] [i32-const 8]]
        [i32-shr-u [var x] [i32-const 3]]]

      [rule i32-rem-u-one [[x i32]]
        [i32-rem-u [var x] [i32-const 1]]
        [i32-const 0]]

      [rule i32-rem-s-one [[x i32]]
        [i32-rem-s [var x] [i32-const 1]]
        [i32-const 0]]

      [rule i32-rem-u-by-2 [[x i32]]
        [i32-rem-u [var x] [i32-const 2]]
        [i32-and [var x] [i32-const 1]]]

      [rule i32-rem-u-by-4 [[x i32]]
        [i32-rem-u [var x] [i32-const 4]]
        [i32-and [var x] [i32-const 3]]]

      [rule i32-rem-u-by-8 [[x i32]]
        [i32-rem-u [var x] [i32-const 8]]
        [i32-and [var x] [i32-const 7]]]

      [rule i32-add-sub-cancel [[x i32] [y i32]]
        [i32-sub [i32-add [var x] [var y]] [var y]]
        [var x]]

      [rule i32-sub-add-cancel [[x i32] [y i32]]
        [i32-add [i32-sub [var x] [var y]] [var y]]
        [var x]]

      [rule i32-eq-self [[x i32]]
        [i32-eq [var x] [var x]]
        [i32-const 1]]

      [rule i32-ne-self [[x i32]]
        [i32-ne [var x] [var x]]
        [i32-const 0]]

      [rule i32-lt-s-self [[x i32]]
        [i32-lt-s [var x] [var x]]
        [i32-const 0]]

      [rule i32-lt-u-self [[x i32]]
        [i32-lt-u [var x] [var x]]
        [i32-const 0]]

      [rule i32-le-s-self [[x i32]]
        [i32-le-s [var x] [var x]]
        [i32-const 1]]

      [rule i32-le-u-self [[x i32]]
        [i32-le-u [var x] [var x]]
        [i32-const 1]]

      [rule i32-lt-u-zero [[x i32]]
        [i32-lt-u [var x] [i32-const 0]]
        [i32-const 0]]

      [rule i32-ge-u-zero [[x i32]]
        [i32-ge-u [var x] [i32-const 0]]
        [i32-const 1]]

      [rule i32-eq-zero [[x i32]]
        [i32-eq [var x] [i32-const 0]]
        [i32-eqz [var x]]]

      [rule i32-eqz-sub [[x i32] [y i32]]
        [i32-eqz [i32-sub [var x] [var y]]]
        [i32-eq [var x] [var y]]]

      [rule i32-eqz-xor [[x i32] [y i32]]
        [i32-eqz [i32-xor [var x] [var y]]]
        [i32-eq [var x] [var y]]]

      [rule i32-eqz-eq [[x i32] [y i32]]
        [i32-eqz [i32-eq [var x] [var y]]]
        [i32-ne [var x] [var y]]]

      [rule i32-eqz-ne [[x i32] [y i32]]
        [i32-eqz [i32-ne [var x] [var y]]]
        [i32-eq [var x] [var y]]]

      [rule i32-eqz-lt-s [[x i32] [y i32]]
        [i32-eqz [i32-lt-s [var x] [var y]]]
        [i32-ge-s [var x] [var y]]]

      [rule i32-eqz-lt-u [[x i32] [y i32]]
        [i32-eqz [i32-lt-u [var x] [var y]]]
        [i32-ge-u [var x] [var y]]]

      [rule i32-eqz-ge-s [[x i32] [y i32]]
        [i32-eqz [i32-ge-s [var x] [var y]]]
        [i32-lt-s [var x] [var y]]]

      [rule i32-eqz-ge-u [[x i32] [y i32]]
        [i32-eqz [i32-ge-u [var x] [var y]]]
        [i32-lt-u [var x] [var y]]]

      [rule i32-eqz-gt-s [[x i32] [y i32]]
        [i32-eqz [i32-gt-s [var x] [var y]]]
        [i32-le-s [var x] [var y]]]

      [rule i32-eqz-gt-u [[x i32] [y i32]]
        [i32-eqz [i32-gt-u [var x] [var y]]]
        [i32-le-u [var x] [var y]]]

      [rule i32-eqz-le-s [[x i32] [y i32]]
        [i32-eqz [i32-le-s [var x] [var y]]]
        [i32-gt-s [var x] [var y]]]

      [rule i32-eqz-le-u [[x i32] [y i32]]
        [i32-eqz [i32-le-u [var x] [var y]]]
        [i32-gt-u [var x] [var y]]]

      [rule i64-mul-by-2 [[x i64]]
        [i64-mul [var x] [i64-const 2]]
        [i64-shl [var x] [i64-const 1]]]

      [rule i64-mul-by-4 [[x i64]]
        [i64-mul [var x] [i64-const 4]]
        [i64-shl [var x] [i64-const 2]]]

      [rule i64-mul-by-8 [[x i64]]
        [i64-mul [var x] [i64-const 8]]
        [i64-shl [var x] [i64-const 3]]]

      [rule i64-mul-by-16 [[x i64]]
        [i64-mul [var x] [i64-const 16]]
        [i64-shl [var x] [i64-const 4]]]

      [rule i64-mul-one [[x i64]]
        [i64-mul [var x] [i64-const 1]]
        [var x]]

      [rule i64-mul-zero [[x i64]]
        [i64-mul [var x] [i64-const 0]]
        [i64-const 0]]

      [rule i64-add-zero [[x i64]]
        [i64-add [var x] [i64-const 0]]
        [var x]]

      [rule i64-sub-zero [[x i64]]
        [i64-sub [var x] [i64-const 0]]
        [var x]]

      [rule i64-sub-self [[x i64]]
        [i64-sub [var x] [var x]]
        [i64-const 0]]

      [rule i64-xor-self [[x i64]]
        [i64-xor [var x] [var x]]
        [i64-const 0]]

      [rule i64-xor-zero [[x i64]]
        [i64-xor [var x] [i64-const 0]]
        [var x]]

      [rule i64-and-zero [[x i64]]
        [i64-and [var x] [i64-const 0]]
        [i64-const 0]]

      [rule i64-and-self [[x i64]]
        [i64-and [var x] [var x]]
        [var x]]

      [rule i64-and-ones [[x i64]]
        [i64-and [var x] [i64-const -1]]
        [var x]]

      [rule i64-or-self [[x i64]]
        [i64-or [var x] [var x]]
        [var x]]

      [rule i64-or-zero [[x i64]]
        [i64-or [var x] [i64-const 0]]
        [var x]]

      [rule i64-or-ones [[x i64]]
        [i64-or [var x] [i64-const -1]]
        [i64-const -1]]

      [rule i64-not-not [[x i64]]
        [i64-xor [i64-xor [var x] [i64-const -1]] [i64-const -1]]
        [var x]]

      [rule i64-shl-zero [[x i64]]
        [i64-shl [var x] [i64-const 0]]
        [var x]]

      [rule i64-shr-s-zero [[x i64]]
        [i64-shr-s [var x] [i64-const 0]]
        [var x]]

      [rule i64-shr-u-zero [[x i64]]
        [i64-shr-u [var x] [i64-const 0]]
        [var x]]

      [rule i64-rotl-zero [[x i64]]
        [i64-rotl [var x] [i64-const 0]]
        [var x]]

      [rule i64-rotr-zero [[x i64]]
        [i64-rotr [var x] [i64-const 0]]
        [var x]]

      [rule i64-div-u-one [[x i64]]
        [i64-div-u [var x] [i64-const 1]]
        [var x]]

      [rule i64-div-s-one [[x i64]]
        [i64-div-s [var x] [i64-const 1]]
        [var x]]

      [rule i64-div-u-by-2 [[x i64]]
        [i64-div-u [var x] [i64-const 2]]
        [i64-shr-u [var x] [i64-const 1]]]

      [rule i64-div-u-by-4 [[x i64]]
        [i64-div-u [var x] [i64-const 4]]
        [i64-shr-u [var x] [i64-const 2]]]

      [rule i64-div-u-by-8 [[x i64]]
        [i64-div-u [var x] [i64-const 8]]
        [i64-shr-u [var x] [i64-const 3]]]

      [rule i64-rem-u-one [[x i64]]
        [i64-rem-u [var x] [i64-const 1]]
        [i64-const 0]]

      [rule i64-rem-s-one [[x i64]]
        [i64-rem-s [var x] [i64-const 1]]
        [i64-const 0]]

      [rule i64-rem-u-by-2 [[x i64]]
        [i64-rem-u [var x] [i64-const 2]]
        [i64-and [var x] [i64-const 1]]]

      [rule i64-rem-u-by-4 [[x i64]]
        [i64-rem-u [var x] [i64-const 4]]
        [i64-and [var x] [i64-const 3]]]

      [rule i64-rem-u-by-8 [[x i64]]
        [i64-rem-u [var x] [i64-const 8]]
        [i64-and [var x] [i64-const 7]]]

      [rule i64-add-sub-cancel [[x i64] [y i64]]
        [i64-sub [i64-add [var x] [var y]] [var y]]
        [var x]]

      [rule i64-sub-add-cancel [[x i64] [y i64]]
        [i64-add [i64-sub [var x] [var y]] [var y]]
        [var x]]

      [rule i64-eq-self [[x i64]]
        [i64-eq [var x] [var x]]
        [i32-const 1]]

      [rule i64-ne-self [[x i64]]
        [i64-ne [var x] [var x]]
        [i32-const 0]]

      [rule i64-lt-s-self [[x i64]]
        [i64-lt-s [var x] [var x]]
        [i32-const 0]]

      [rule i64-lt-u-self [[x i64]]
        [i64-lt-u [var x] [var x]]
        [i32-const 0]]

      [rule i64-le-s-self [[x i64]]
        [i64-le-s [var x] [var x]]
        [i32-const 1]]

      [rule i64-le-u-self [[x i64]]
        [i64-le-u [var x] [var x]]
        [i32-const 1]]

      [rule i64-lt-u-zero [[x i64]]
        [i64-lt-u [var x] [i64-const 0]]
        [i32-const 0]]

      [rule i64-ge-u-zero [[x i64]]
        [i64-ge-u [var x] [i64-const 0]]
        [i32-const 1]]

      [rule i64-eq-zero [[x i64]]
        [i64-eq [var x] [i64-const 0]]
        [i64-eqz [var x]]]

      [rule i64-eqz-sub [[x i64] [y i64]]
        [i64-eqz [i64-sub [var x] [var y]]]
        [i64-eq [var x] [var y]]]

      [rule i64-eqz-xor [[x i64] [y i64]]
        [i64-eqz [i64-xor [var x] [var y]]]
        [i64-eq [var x] [var y]]]

      [rule i64-eqz-eq [[x i64] [y i64]]
        [i32-eqz [i64-eq [var x] [var y]]]
        [i64-ne [var x] [var y]]]

      [rule i64-eqz-ne [[x i64] [y i64]]
        [i32-eqz [i64-ne [var x] [var y]]]
        [i64-eq [var x] [var y]]]

      [rule i64-eqz-lt-s [[x i64] [y i64]]
        [i32-eqz [i64-lt-s [var x] [var y]]]
        [i64-ge-s [var x] [var y]]]

      [rule i64-eqz-lt-u [[x i64] [y i64]]
        [i32-eqz [i64-lt-u [var x] [var y]]]
        [i64-ge-u [var x] [var y]]]

      [rule i64-eqz-ge-s [[x i64] [y i64]]
        [i32-eqz [i64-ge-s [var x] [var y]]]
        [i64-lt-s [var x] [var y]]]

      [rule i64-eqz-ge-u [[x i64] [y i64]]
        [i32-eqz [i64-ge-u [var x] [var y]]]
        [i64-lt-u [var x] [var y]]]

      [rule i64-eqz-gt-s [[x i64] [y i64]]
        [i32-eqz [i64-gt-s [var x] [var y]]]
        [i64-le-s [var x] [var y]]]

      [rule i64-eqz-gt-u [[x i64] [y i64]]
        [i32-eqz [i64-gt-u [var x] [var y]]]
        [i64-le-u [var x] [var y]]]

      [rule i64-eqz-le-s [[x i64] [y i64]]
        [i32-eqz [i64-le-s [var x] [var y]]]
        [i64-gt-s [var x] [var y]]]

      [rule i64-eqz-le-u [[x i64] [y i64]]
        [i32-eqz [i64-le-u [var x] [var y]]]
        [i64-gt-u [var x] [var y]]]

      [rule i32-eqz-eqz-eqz [[x i32]]
        [i32-eqz [i32-eqz [i32-eqz [var x]]]]
        [i32-eqz [var x]]]

      [rule i32-ne-zero-eqz [[x i32]]
        [i32-ne [i32-eqz [var x]] [i32-const 0]]
        [i32-eqz [var x]]]

      [rule wrap-extend-s [[x i32]]
        [i32-wrap-i64 [i64-extend-i32-s [var x]]]
        [var x]]

      [rule wrap-extend-u [[x i32]]
        [i32-wrap-i64 [i64-extend-i32-u [var x]]]
        [var x]]

      [rule i32-extend8-idem [[x i32]]
        [i32-extend8-s [i32-extend8-s [var x]]]
        [i32-extend8-s [var x]]]

      [rule i32-extend16-idem [[x i32]]
        [i32-extend16-s [i32-extend16-s [var x]]]
        [i32-extend16-s [var x]]]

      [rule i64-extend32-of-extend-s [[x i32]]
        [i64-extend32-s [i64-extend-i32-s [var x]]]
        [i64-extend-i32-s [var x]]]

      [rule i64-eqz-extend-u [[x i32]]
        [i64-eqz [i64-extend-i32-u [var x]]]
        [i32-eqz [var x]]]

      [rule i64-eqz-extend-s [[x i32]]
        [i64-eqz [i64-extend-i32-s [var x]]]
        [i32-eqz [var x]]]])

\\ ---- Export to Rosette S-expr for Z3 Certification ----
(define wasm.emit-sexpr
  [var X] -> (str X)
  [Op A] -> (cn "(" (cn (str Op) (cn " " (cn (wasm.emit-sexpr A) ")"))))
  [Op A B] -> (cn "(" (cn (str Op) (cn " " (cn (wasm.emit-sexpr A) (cn " " (cn (wasm.emit-sexpr B) ")"))))))
  [Op A B C] -> (cn "(" (cn (str Op) (cn " " (cn (wasm.emit-sexpr A) (cn " " (cn (wasm.emit-sexpr B) (cn " " (cn (wasm.emit-sexpr C) ")"))))))))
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
