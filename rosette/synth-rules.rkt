#lang rosette

;; Solver-backed rule synthesis for the generic profile.
;;
;; Input:  (target <name> <count> ((x0 i32) ...) <expr>) forms, as printed by
;;         `wasm-sexpr-bridge targets` — expressions real code still contains
;;         after the current rules have run.
;; Output: (rule <name> <params> <expr> <cheaper-expr>) forms on stdout.
;;
;; The bridge's own search (`propose`) only tries constants it can guess.
;; This file covers the other half: for each shape `(op x ??)`, `(op ?? x)`
;; and, with --depth 2, `(op2 (op1 x ??) ??)`, Z3 is asked for constants that
;; make the shape equal to the target for *all* inputs, traps included
;; (exists-forall, solved by Rosette's CEGIS loop). Shapes are enumerated
;; here in Racket; only the constants are symbolic.
;;
;; Every rule printed here is still passed through certify-rules.rkt by
;; scripts/learn.sh, so this file is not part of the trusted base.

(require (only-in racket/base
                  read eof-object? printf eprintf error
                  call-with-input-file current-command-line-arguments
                  for for/list for/hash in-list
                  hash-set string->symbol symbol->string string-append
                  string->number substring string-length
                  with-handlers exn:fail? exn-message
                  vector->list member assq void)
         rosette/solver/smt/z3
         "wasm-semantics.rkt")

(define (fresh ty)
  (if (eq? ty 'i64)
      (let () (define-symbolic* v (bitvector 64)) v)
      (let () (define-symbolic* v (bitvector 32)) v)))

;; ---- A little static information about expressions ----

(define compare-suffixes '("eq" "ne" "lt-s" "lt-u" "gt-s" "gt-u" "le-s" "le-u" "ge-s" "ge-u"))
(define arith-suffixes
  '("add" "sub" "mul" "and" "or" "xor" "shl" "shr-s" "shr-u" "rotl" "rotr"
    "div-s" "div-u" "rem-s" "rem-u"))

(define (op-symbol ty suffix)
  (string->symbol (string-append (symbol->string ty) "-" suffix)))

;; Binary operators taking two `ty` operands: (name . result-type).
(define (binary-ops ty)
  (append (for/list ([s (in-list arith-suffixes)]) (cons (op-symbol ty s) ty))
          (for/list ([s (in-list compare-suffixes)]) (cons (op-symbol ty s) 'i32))))

;; The operators --depth 2 nests; kept small because it is quadratic.
(define (inner-ops ty)
  (for/list ([s (in-list '("add" "sub" "mul" "and" "or" "xor" "shl" "shr-s" "shr-u"))])
    (cons (op-symbol ty s) ty)))

(define (expr-type expr params)
  (cond
    [(symbol? expr) (cadr (assq expr params))]
    [(eq? (car expr) 'i32-const) 'i32]
    [(eq? (car expr) 'i64-const) 'i64]
    [(eq? (car expr) 'select) (expr-type (cadr expr) params)]
    [else
     (define name (symbol->string (car expr)))
     (define suffix (substring name 4 (string-length name)))
     (cond
       [(or (member suffix compare-suffixes) (equal? suffix "eqz") (equal? suffix "wrap-i64")) 'i32]
       [(equal? (substring name 0 3) "i64") 'i64]
       [else 'i32])]))

(define (op-count expr)
  (cond
    [(symbol? expr) 0]
    [(or (eq? (car expr) 'i32-const) (eq? (car expr) 'i64-const)) 0]
    [else (+ 1 (apply + (for/list ([e (in-list (cdr expr))]) (op-count e))))]))

(define (subst expr name value)
  (cond
    [(eq? expr name) value]
    [(pair? expr) (for/list ([e (in-list expr)]) (subst e name value))]
    [else expr]))

;; ---- One exists-forall query ----

;; `holes` is a list of (name . type); `rhs` mentions those names.
;; Returns `rhs` with constants filled in, or #f.
(define (solve-shape params lhs rhs holes)
  (clear-vc!)
  (define vars (for/list ([p (in-list params)]) (fresh (cadr p))))
  (define hole-vals (for/list ([h (in-list holes)]) (fresh (cdr h))))
  (define env
    (for/hash ([p (in-list params)] [v (in-list vars)])
      (values (car p) v)))
  (define env+holes
    (let loop ([e env] [hs holes] [vs hole-vals])
      (if (null? hs) e (loop (hash-set e (car (car hs)) (car vs)) (cdr hs) (cdr vs)))))
  (define sol
    (with-handlers ([exn:fail? (lambda (e) #f)])
      (synthesize
       #:forall vars
       #:guarantee (assert (outcome-equal? (eval-expr lhs env) (eval-expr rhs env+holes))))))
  (and sol
       (sat? sol)
       (let ([model (complete-solution sol hole-vals)])
         (let loop ([e rhs] [hs holes] [vs hole-vals])
           (if (null? hs)
               e
               (loop (subst e
                            (car (car hs))
                            (list (if (eq? (cdr (car hs)) 'i64) 'i64-const 'i32-const)
                                  (bitvector->integer (evaluate (car vs) model))))
                     (cdr hs)
                     (cdr vs)))))))

;; ---- Shapes ----

;; All (rhs . holes) worth trying for a target of type `ty`, cheapest first.
(define (shapes params ty depth)
  (define one-op
    (apply append
           (for/list ([p (in-list params)])
             (define v (car p))
             (define vty (cadr p))
             (apply append
                    (for/list ([op (in-list (binary-ops vty))])
                      (if (eq? (cdr op) ty)
                          (list (cons (list (car op) v 'hole0) (list (cons 'hole0 vty)))
                                (cons (list (car op) 'hole0 v) (list (cons 'hole0 vty))))
                          '()))))))
  (define two-op
    (if (< depth 2)
        '()
        (apply append
               (for/list ([p (in-list params)])
                 (define v (car p))
                 (define vty (cadr p))
                 (if (eq? vty ty)
                     (apply append
                            (for/list ([op1 (in-list (inner-ops vty))])
                              (for/list ([op2 (in-list (inner-ops vty))])
                                (cons (list (car op2) (list (car op1) v 'hole0) 'hole1)
                                      (list (cons 'hole0 vty) (cons 'hole1 vty))))))
                     '())))))
  (append one-op two-op))

(define (synthesize-target name params lhs depth)
  (define ty (expr-type lhs params))
  (define budget (op-count lhs))
  (let loop ([candidates (shapes params ty depth)])
    (cond
      [(null? candidates) #f]
      [(>= (op-count (car (car candidates))) budget) #f] ; not cheaper (shapes are sorted)
      [else
       (define found (solve-shape params lhs (car (car candidates)) (cdr (car candidates))))
       (if found
           (list 'rule name params lhs found)
           (loop (cdr candidates)))])))

;; ---- Driver ----

(define (synthesize-file path depth)
  (call-with-input-file path
    (lambda (in)
      (let loop ([seen 0] [found 0])
        (define form (read in))
        (cond
          [(eof-object? form)
           (eprintf "synth-rules: ~a targets, ~a rules synthesized\n" seen found)]
          [(and (list? form) (eq? (car form) 'target))
           (define name (cadr form))
           (define params (cadddr form))
           (define lhs (car (cddddr form)))
           (define rule
             (with-handlers ([exn:fail? (lambda (e)
                                          (eprintf "synth-rules: skipping ~a: ~a\n" name (exn-message e))
                                          #f)])
               (synthesize-target name params lhs depth)))
           (when rule
             (printf "~s\n" rule))
           (loop (+ seen 1) (if rule (+ found 1) found))]
          [else (error 'synth-rules "expected (target name count params expr), got: ~a" form)])))))

(module+ main
  ;; usage: racket synth-rules.rkt [--timeout <ms>] [--depth <1|2>] <targets-file>
  (define timeout-ms 5000)
  (define depth 1)
  (define path #f)
  (let loop ([xs (vector->list (current-command-line-arguments))])
    (cond
      [(null? xs) (void)]
      [(and (equal? (car xs) "--timeout") (pair? (cdr xs)))
       (set! timeout-ms (string->number (cadr xs)))
       (loop (cddr xs))]
      [(and (equal? (car xs) "--depth") (pair? (cdr xs)))
       (set! depth (string->number (cadr xs)))
       (loop (cddr xs))]
      [else
       (set! path (car xs))
       (loop (cdr xs))]))
  (unless path
    (error 'synth-rules "usage: racket synth-rules.rkt [--timeout <ms>] [--depth <1|2>] <targets-file>"))
  ;; A shape Z3 cannot decide in time is simply not proposed.
  (when (and (number? timeout-ms) (> timeout-ms 0))
    (current-solver (z3 #:options (hash ':timeout timeout-ms))))
  (synthesize-file path depth))
