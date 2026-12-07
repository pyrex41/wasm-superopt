#lang rosette

(require (only-in racket/base
                  read eof-object? printf error
                  call-with-input-file for/hash in-list)
         (only-in racket/cmdline command-line)
         "wasm-semantics.rkt")

(define (certify-rule name params lhs rhs)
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
  (if (unsat? sol)
      (printf "CERTIFIED [UNSAT]: ~a\n" name)
      (error 'certify-rule "UNSOUND RULE ~a — counterexample: ~a" name (evaluate env sol))))

(define (certify-file path)
  (call-with-input-file path
    (lambda (in)
      (let loop ()
        (define form (read in))
        (unless (eof-object? form)
          (unless (and (list? form) (eq? (car form) 'rule))
            (error 'certify-rules "expected (rule name params lhs rhs), got: ~a" form))
          (certify-rule (cadr form) (caddr form) (cadddr form) (car (cddddr form)))
          (loop))))))

(module+ main
  (define path (command-line #:args (rules-file) rules-file))
  (certify-file path))
