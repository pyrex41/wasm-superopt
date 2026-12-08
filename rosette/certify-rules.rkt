#lang rosette

;; Z3 certifier for rewrite rules: proves lhs == rhs for all inputs over full
;; 32/64-bit bitvectors, including whether they trap.
;;
;;   racket certify-rules.rkt rules.sexpr
;;       Strict (build-time) mode: the first rule that is not proven is an error.
;;
;;   racket certify-rules.rkt --keep-going --out certified.sexpr candidates.sexpr
;;       Filter mode, for synthesized candidates: every rule is tried, and only
;;       the proven ones are written to --out.
;;
;;   --timeout <ms>   Z3 timeout per rule. A rule Z3 cannot decide in time is
;;                    "unproven": an error in strict mode, dropped in filter mode.

(require (only-in racket/base
                  read write newline eof-object? printf eprintf error
                  call-with-input-file call-with-output-file
                  current-command-line-arguments vector->list string->number
                  for for/hash in-list reverse void)
         rosette/solver/smt/z3
         "wasm-semantics.rkt")

;; -> 'certified, 'unproven, or a counterexample (a hash from parameter to value)
(define (check-rule params lhs rhs)
  (clear-vc!)
  (define env
    (for/hash ([p (in-list params)])
      (define pname (car p))
      (define pty   (cadr p))
      (define sym
        (if (eq? pty 'i64)
            (let () (define-symbolic* v (bitvector 64)) v)
            (let () (define-symbolic* v (bitvector 32)) v)))
      (values pname sym)))
  (define o1 (eval-expr lhs env))
  (define o2 (eval-expr rhs env))
  (define sol (verify (assert (outcome-equal? o1 o2))))
  (cond
    [(unsat? sol) 'certified]
    [(sat? sol) (evaluate env sol)]
    [else 'unproven]))

(define (certify-rule name params lhs rhs)
  (define result (check-rule params lhs rhs))
  (cond
    [(eq? result 'certified) (printf "CERTIFIED [UNSAT]: ~a\n" name)]
    [(eq? result 'unproven) (error 'certify-rule "UNPROVEN RULE ~a — Z3 gave no answer (timeout?)" name)]
    [else (error 'certify-rule "UNSOUND RULE ~a — counterexample: ~a" name result)]))

;; Returns the list of forms that were certified. In strict mode an
;; uncertified rule raises instead.
(define (certify-file path keep-going?)
  (call-with-input-file path
    (lambda (in)
      (let loop ([certified '()])
        (define form (read in))
        (cond
          [(eof-object? form) (reverse certified)]
          [(not (and (list? form) (eq? (car form) 'rule)))
           (error 'certify-rules "expected (rule name params lhs rhs), got: ~a" form)]
          [keep-going?
           (define name (cadr form))
           (define result (check-rule (caddr form) (cadddr form) (car (cddddr form))))
           (cond
             [(eq? result 'certified)
              (printf "CERTIFIED [UNSAT]: ~a\n" name)
              (loop (cons form certified))]
             [(eq? result 'unproven)
              (printf "UNPROVEN (dropped): ~a\n" name)
              (loop certified)]
             [else
              (printf "UNSOUND (dropped): ~a — counterexample: ~a\n" name result)
              (loop certified)])]
          [else
           (certify-rule (cadr form) (caddr form) (cadddr form) (car (cddddr form)))
           (loop (cons form certified))])))))

(module+ main
  (define keep-going? #f)
  (define out-path #f)
  (define timeout-ms #f)
  (define path #f)
  (let loop ([xs (vector->list (current-command-line-arguments))])
    (cond
      [(null? xs) (void)]
      [(equal? (car xs) "--keep-going")
       (set! keep-going? #t)
       (loop (cdr xs))]
      [(and (equal? (car xs) "--out") (pair? (cdr xs)))
       (set! out-path (cadr xs))
       (loop (cddr xs))]
      [(and (equal? (car xs) "--timeout") (pair? (cdr xs)))
       (set! timeout-ms (string->number (cadr xs)))
       (loop (cddr xs))]
      [else
       (set! path (car xs))
       (loop (cdr xs))]))
  (unless path
    (error 'certify-rules
           "usage: racket certify-rules.rkt [--keep-going] [--out <file>] [--timeout <ms>] <rules-file>"))
  (when (and (number? timeout-ms) (> timeout-ms 0))
    (current-solver (z3 #:options (hash ':timeout timeout-ms))))
  (define certified (certify-file path keep-going?))
  (when out-path
    (call-with-output-file out-path
      #:exists 'truncate
      (lambda (out)
        (for ([form (in-list certified)])
          (write form out)
          (newline out))))))
