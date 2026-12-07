(define wasm.peephole
  [] -> []
  [[i32-const 0] i32-add | Rest] -> (wasm.peephole Rest)
  [[i32-const 0] i32-sub | Rest] -> (wasm.peephole Rest)
  [[i32-const 2] i32-mul | Rest] -> [[i32-const 1] i32-shl | (wasm.peephole Rest)]
  [[i32-const 4] i32-mul | Rest] -> [[i32-const 2] i32-shl | (wasm.peephole Rest)]
  [[local-get I] [local-get I] i32-xor | Rest] -> [[i32-const 0] | (wasm.peephole Rest)]
  [[local-get I] [local-get I] i32-sub | Rest] -> [[i32-const 0] | (wasm.peephole Rest)]
  [X | Rest] -> [X | (wasm.peephole Rest)])

(define wasm.optimize-fixpoint
  Ins -> (let Next (wasm.peephole Ins)
           (if (= Next Ins) Ins (wasm.optimize-fixpoint Next))))
