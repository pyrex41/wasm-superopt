#lang racket/base

(require racket/cmdline
         racket/file
         racket/port
         racket/string
         json
         (only-in rosette current-solver)
         rosette/solver/smt/z3
         "wasm-ir.rkt"
         "verify-smt.rkt"
         "synth-smt.rkt")

;; ============================================================================
;; Standalone CLI for Racket + Rosette (Z3 SMT) Wasm Superoptimizer
;;
;; Subcommands:
;;   verify      Prove equivalence (or emit Z3 counterexample) between orig & opt
;;   synthesize  Synthesize an equivalent Wasm rewrite offline via Rosette + Z3
;;   cegis       Synthesize + verify in one pass
;;
;; Flags:
;;   --orig <file>       Path to original WAT or JSON spec
;;   --opt <file>        Path to candidate WAT or JSON spec
;;   --sketch <name>     auto | parity | closed-form | peephole | fib-loop
;;   --bound-lo <int>    Optional bounded SMT lower bound
;;   --bound-hi <int>    Optional bounded SMT upper bound
;;   --fuel <int>        Optional symbolic execution fuel limit (default 28)
;;   --timeout <ms>      Optional Z3 solver timeout in milliseconds
;;   --stdin             Read JSON payload from stdin (used by server.ts)
;;   --json              Emit machine-readable JSON on stdout
;; ============================================================================

(define (load-spec-from-file path-str)
  (define text (string-trim (file->string path-str)))
  (if (string-prefix? text "{")
      (json-spec->wasm-func (string->jsexpr text))
      (let ([fns (parse-wat-module text)])
        (if (null? fns)
            (error 'cli "no (func ...) definitions found in ~a" path-str)
            (values (car fns)
                    (for/hash ([f (in-list fns)]) (values (wasm-func-name f) f)))))))

(define (parse-wat-or-spec item)
  (cond
    [(string? item)
     (define fns (parse-wat-module item))
     (if (null? fns)
         (error 'cli "no (func ...) definitions found in WAT string")
         (values (car fns) (for/hash ([f (in-list fns)]) (values (wasm-func-name f) f))))]
    [(hash? item)
     (define fn (json-spec->wasm-func item))
     (define env (hash (wasm-func-name fn) fn))
     (values fn env)]
    [else (error 'cli "unsupported function specification")]))

(define (build-env-from-helpers helpers)
  (for/fold ([acc (hash)]) ([h (in-list helpers)])
    (cond
      [(string? h)
       (for/fold ([a acc]) ([f (in-list (parse-wat-module h))])
         (hash-set a (wasm-func-name f) f))]
      [(hash? h)
       (define f (json-spec->wasm-func h))
       (hash-set acc (wasm-func-name f) f)]
      [else acc])))

(define (run-cli)
  (define orig-path #f)
  (define opt-path #f)
  (define sketch "auto")
  (define bound-lo #f)
  (define bound-hi #f)
  (define fuel 28)
  (define timeout-ms #f)
  (define use-stdin? #f)
  (define json-out? #f)

  (define argv (vector->list (current-command-line-arguments)))
  (define rest-args '())
  (let parse-args ([xs argv])
    (cond
      [(null? xs) (void)]
      [(string=? (car xs) "--orig")
       (when (null? (cdr xs)) (error 'cli "missing value after --orig"))
       (set! orig-path (cadr xs))
       (parse-args (cddr xs))]
      [(string=? (car xs) "--opt")
       (when (null? (cdr xs)) (error 'cli "missing value after --opt"))
       (set! opt-path (cadr xs))
       (parse-args (cddr xs))]
      [(string=? (car xs) "--sketch")
       (when (null? (cdr xs)) (error 'cli "missing value after --sketch"))
       (set! sketch (cadr xs))
       (parse-args (cddr xs))]
      [(string=? (car xs) "--bound-lo")
       (when (null? (cdr xs)) (error 'cli "missing value after --bound-lo"))
       (set! bound-lo (string->number (cadr xs)))
       (parse-args (cddr xs))]
      [(string=? (car xs) "--bound-hi")
       (when (null? (cdr xs)) (error 'cli "missing value after --bound-hi"))
       (set! bound-hi (string->number (cadr xs)))
       (parse-args (cddr xs))]
      [(string=? (car xs) "--fuel")
       (when (null? (cdr xs)) (error 'cli "missing value after --fuel"))
       (set! fuel (string->number (cadr xs)))
       (parse-args (cddr xs))]
      [(string=? (car xs) "--timeout")
       (when (null? (cdr xs)) (error 'cli "missing value after --timeout"))
       (set! timeout-ms (string->number (cadr xs)))
       (parse-args (cddr xs))]
      [(string=? (car xs) "--stdin")
       (set! use-stdin? #t)
       (parse-args (cdr xs))]
      [(string=? (car xs) "--json")
       (set! json-out? #t)
       (parse-args (cdr xs))]
      [else
       (set! rest-args (append rest-args (list (car xs))))
       (parse-args (cdr xs))]))

  (define cmd (if (pair? rest-args) (car rest-args) "verify"))

  (with-handlers ([exn:fail?
                   (lambda (e)
                     (define err-obj (hash 'ok #f 'error (exn-message e)))
                     (if json-out?
                         (begin (write-json err-obj) (newline))
                         (eprintf "Error: ~a\n" (exn-message e)))
                     (exit 1))])
    (define result
      (cond
        [use-stdin?
         (define payload (read-json (current-input-port)))
         (unless (hash? payload)
           (error 'cli "expected JSON object on stdin"))
         (define helper-env (build-env-from-helpers (hash-ref payload 'helperFunctions '())))
         (define p-lo (hash-ref payload 'boundLo bound-lo))
         (define p-hi (hash-ref payload 'boundHi bound-hi))
         (define p-fuel (hash-ref payload 'fuel fuel))
         (define p-timeout (hash-ref payload 'timeoutMs timeout-ms))
         (define p-sketch (hash-ref payload 'sketch sketch))
         (when (and (number? p-timeout) (> p-timeout 0))
           (current-solver (z3 #:options (hash ':timeout p-timeout))))
         (define-values (orig-fn orig-env) (parse-wat-or-spec (hash-ref payload 'orig)))
         (define merged-env
           (for/fold ([e helper-env]) ([(k v) (in-hash orig-env)])
             (hash-set e k v)))
         (cond
           [(string=? cmd "verify")
            (define-values (opt-fn _opt-env) (parse-wat-or-spec (hash-ref payload 'opt)))
            (hash-set (verify-wasm-equivalence-smt orig-fn opt-fn
                                                   #:env-fns merged-env
                                                   #:bound-lo (if (number? p-lo) p-lo #f)
                                                   #:bound-hi (if (number? p-hi) p-hi #f)
                                                   #:fuel (if (number? p-fuel) p-fuel 28))
                      'ok #t)]
           [(or (string=? cmd "synthesize") (string=? cmd "cegis"))
            (synthesize-wasm-smt orig-fn #:env-fns merged-env #:sketch p-sketch)]
           [else (error 'cli "unknown subcommand: ~a" cmd)])]

        [else
         (unless orig-path (error 'cli "missing --orig <file> (or pass --stdin)"))
         (when (and (number? timeout-ms) (> timeout-ms 0))
           (current-solver (z3 #:options (hash ':timeout timeout-ms))))
         (define-values (orig-fn orig-env) (parse-wat-or-spec (file->string orig-path)))
         (cond
           [(string=? cmd "verify")
            (unless opt-path (error 'cli "missing --opt <file>"))
            (define-values (opt-fn _opt-env) (parse-wat-or-spec (file->string opt-path)))
            (hash-set (verify-wasm-equivalence-smt orig-fn opt-fn
                                                   #:env-fns orig-env
                                                   #:bound-lo bound-lo
                                                   #:bound-hi bound-hi
                                                   #:fuel (if (number? fuel) fuel 28))
                      'ok #t)]
           [(or (string=? cmd "synthesize") (string=? cmd "cegis"))
            (synthesize-wasm-smt orig-fn #:env-fns orig-env #:sketch sketch)]
           [else (error 'cli "unknown subcommand: ~a" cmd)])]))

    (if json-out?
        (begin (write-json result) (newline))
        (printf "~s\n" result))))

(module+ main
  (run-cli))
