\\ Structural validator + bounded 62-bit fixnum interpreter + differential oracle
\\ for shen-jit .sbc code objects (mirroring lib/native.shen + verifier.ts).

\\ ---- 1. Structural Validator (slot bounds, no writes to slots 0/1, jump targets) ----

(define sbc.collect-labels
  [] -> []
  [[label L] | Rest] -> [L | (sbc.collect-labels Rest)]
  [_ | Rest] -> (sbc.collect-labels Rest))

(define sbc.valid-dst?
  FrameSize D -> (and (integer? D) (>= D 2) (< D FrameSize)))

(define sbc.valid-op?
  _ [const _] -> true
  FrameSize S -> (and (integer? S) (>= S 2) (< S FrameSize)))

(define sbc.validate-instr
  FrameSize _ [move D S] -> (and (sbc.valid-dst? FrameSize D) (sbc.valid-op? FrameSize S))
  FrameSize _ [const D _] -> (sbc.valid-dst? FrameSize D)
  FrameSize _ [prim D _ A B] ->
    (and (sbc.valid-dst? FrameSize D) (sbc.valid-op? FrameSize A) (sbc.valid-op? FrameSize B))
  FrameSize _ [prim D _ A] ->
    (and (sbc.valid-dst? FrameSize D) (sbc.valid-op? FrameSize A))
  _ Labels [jump L] -> (element? L Labels)
  FrameSize Labels [jump-if-false S L] -> (and (sbc.valid-op? FrameSize S) (element? L Labels))
  _ _ [label _] -> true
  FrameSize _ [return O] -> (sbc.valid-op? FrameSize O)
  _ _ _ -> false)

(define sbc.validate-all
  _ _ [] -> true
  FrameSize Labels [I | Rest] ->
    (if (sbc.validate-instr FrameSize Labels I)
        (sbc.validate-all FrameSize Labels Rest)
        [invalid-instr I]))

(define sbc.validate
  FrameSize Instrs -> (sbc.validate-all FrameSize (sbc.collect-labels Instrs) Instrs))

\\ ---- 2. Bounded .sbc Register-VM Interpreter (with scaled overflow bound M) ----

(define sbc.get-slot
  S [[S V] | _] -> V
  S [_ | Rest] -> (sbc.get-slot S Rest)
  S [] -> (error "sbc.vm: uninitialized slot ~A" S))

(define sbc.set-slot
  S V [] -> [[S V]]
  S V [[S _] | Rest] -> [[S V] | Rest]
  S V [Pair | Rest] -> [Pair | (sbc.set-slot S V Rest)])

(define sbc.read-op
  _ [const K] -> K
  Slots S -> (sbc.get-slot S Slots))

(define sbc.in-range?
  M V -> (and (>= V (- 0 M)) (< V M)))

(define sbc.exec-prim
  M fx+ A B -> (let R (+ A B) (if (sbc.in-range? M R) [ok R] [overflow]))
  M fx- A B -> (let R (- A B) (if (sbc.in-range? M R) [ok R] [overflow]))
  M fx* A B -> (let R (* A B) (if (sbc.in-range? M R) [ok R] [overflow]))
  M fxash A 1 -> (let R (* A 2) (if (sbc.in-range? M R) [ok R] [overflow]))
  _ fx> A B -> [ok (> A B)]
  _ fx< A B -> [ok (< A B)]
  _ fx= A B -> [ok (= A B)]
  _ Op _ _ -> (error "sbc.vm: unsupported prim ~A" Op))

(define sbc.find-label
  L [[label L] | Rest] -> Rest
  L [_ | Rest] -> (sbc.find-label L Rest)
  L [] -> (error "sbc.vm: missing label ~A" L))

(define sbc.step
  _ _ _ [] _ -> [err fell-off-end]
  _ _ _ _ 0 -> [err out-of-fuel]
  M All Slots [[label _] | Rest] Fuel -> (sbc.step M All Slots Rest (- Fuel 1))
  M All Slots [[jump L] | _] Fuel -> (sbc.step M All Slots (sbc.find-label L All) (- Fuel 1))
  M All Slots [[jump-if-false S L] | Rest] Fuel ->
    (let V (sbc.read-op Slots S)
      (if (= V false)
          (sbc.step M All Slots (sbc.find-label L All) (- Fuel 1))
          (sbc.step M All Slots Rest (- Fuel 1))))
  M All Slots [[move D S] | Rest] Fuel ->
    (sbc.step M All (sbc.set-slot D (sbc.read-op Slots S) Slots) Rest (- Fuel 1))
  M All Slots [[const D K] | Rest] Fuel ->
    (sbc.step M All (sbc.set-slot D K Slots) Rest (- Fuel 1))
  M All Slots [[prim D Op A B] | Rest] Fuel ->
    (let Res (sbc.exec-prim M Op (sbc.read-op Slots A) (sbc.read-op Slots B))
      (if (= (hd Res) ok)
          (sbc.step M All (sbc.set-slot D (hd (tl Res)) Slots) Rest (- Fuel 1))
          Res))
  _ _ Slots [[return O] | _] _ -> [ok (sbc.read-op Slots O)])

(define sbc.run
  M Instrs Args -> (sbc.step M Instrs (sbc.init-slots 2 Args) Instrs 1000))

(define sbc.init-slots
  _ [] -> []
  Idx [A | Rest] -> [[Idx A] | (sbc.init-slots (+ Idx 1) Rest)])

\\ ---- 3. Differential Oracle ----

(define sbc.verify-diff-cases
  _ _ _ [] -> proved
  M Orig Opt [Args | Rest] ->
    (let O1 (sbc.run M Orig Args)
         O2 (sbc.run M Opt Args)
      (if (= O1 O2)
          (sbc.verify-diff-cases M Orig Opt Rest)
          [counterexample Args O1 O2])))

(define sbc.verify-diff
  M FrameSize Orig Opt TestCases ->
    (let V (sbc.validate FrameSize Opt)
      (if (= V true)
          (sbc.verify-diff-cases M Orig Opt TestCases)
          V)))
