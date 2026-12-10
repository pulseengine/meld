;; #600: uf(a: list<string>, b: list<list<string>>) -> u32.
;; utf16 caller, utf8 callee. The callee folds every length and byte it is given
;; into one hash, so a string left in the caller's encoding or at the caller's
;; address changes the answer.
(component
  (component $C
    (core module $M
      (memory (export "mem") 1)
      (global $next (mut i32) (i32.const 1024))
      (global $h (mut i32) (i32.const 17))
      (func (export "realloc") (param $old i32) (param $osize i32) (param $align i32) (param $nsize i32) (result i32)
        (local $r i32)
        (if (i32.and (i32.ne (local.get $old) (i32.const 0))
                     (i32.le_u (local.get $nsize) (local.get $osize)))
          (then (return (local.get $old))))
        (global.set $next (i32.and (i32.add (global.get $next) (i32.const 7)) (i32.const -8)))
        (local.set $r (global.get $next))
        (global.set $next (i32.add (global.get $next) (local.get $nsize)))
        (if (i32.ne (local.get $old) (i32.const 0))
          (then (memory.copy (local.get $r) (local.get $old) (local.get $osize))))
        (local.get $r))
      (func $mix (param $v i32)
        (global.set $h (i32.add (i32.mul (global.get $h) (i32.const 31)) (local.get $v))))
      (func $str (param $p i32) (param $len i32)
        (local $i i32)
        (call $mix (local.get $len))
        (block $done (loop $l
          (br_if $done (i32.ge_u (local.get $i) (local.get $len)))
          (call $mix (i32.load8_u (i32.add (local.get $p) (local.get $i))))
          (local.set $i (i32.add (local.get $i) (i32.const 1)))
          (br $l))))
      (func (export "uf") (param $ap i32) (param $an i32) (param $lp i32) (param $ln i32) (result i32)
        (local $i i32) (local $b i32)
        (call $mix (local.get $an))
        (block $done (loop $l
          (br_if $done (i32.ge_u (local.get $i) (local.get $an)))
          (local.set $b (i32.add (local.get $ap) (i32.mul (local.get $i) (i32.const 8))))
          (call $str (i32.load (local.get $b)) (i32.load offset=4 (local.get $b)))
          (local.set $i (i32.add (local.get $i) (i32.const 1)))
          (br $l)))
        (local.set $i (i32.const 0))
        (call $mix (local.get $ln))
        (block $done (loop $l
          (br_if $done (i32.ge_u (local.get $i) (local.get $ln)))
          (local.set $b (i32.add (local.get $lp) (i32.mul (local.get $i) (i32.const 8))))
          (call $str (i32.load (local.get $b)) (i32.load offset=4 (local.get $b)))
          (call $mix (i32.load offset=4 (local.get $b))) (local.set $b (i32.load (local.get $b))) (call $str (i32.load (local.get $b)) (i32.load offset=4 (local.get $b)))
          (local.set $i (i32.add (local.get $i) (i32.const 1)))
          (br $l)))
        (global.get $h)))
    (core instance $m (instantiate $M))
    (func (export "uf") (param "a" (list string)) (param "b" (list (list string))) (result u32)
      (canon lift (core func $m "uf") string-encoding=utf8
        (memory (core memory $m "mem")) (realloc (core func $m "realloc")))))
  (component $D
    (import "uf" (func $f (param "a" (list string)) (param "b" (list (list string))) (result u32)))
    (core module $Libc
      (memory (export "mem") 1)
      (global $next (mut i32) (i32.const 1024))
      (func (export "realloc") (param $old i32) (param $osize i32) (param $align i32) (param $nsize i32) (result i32)
        (local $r i32)
        (global.set $next (i32.and (i32.add (global.get $next) (i32.const 7)) (i32.const -8)))
        (local.set $r (global.get $next))
        (global.set $next (i32.add (global.get $next) (local.get $nsize)))
        (local.get $r))
      (data (i32.const 64) "a\00\e9\00\ac\20")
      (data (i32.const 96) "\40\00\00\00\03\00\00\00")
      (data (i32.const 112) "\60\00\00\00\01\00\00\00"))
    (core instance $libc (instantiate $Libc))
    (core func $f' (canon lower (func $f) string-encoding=utf16
      (memory (core memory $libc "mem")) (realloc (core func $libc "realloc"))))
    (core module $Main
      (import "" "mem" (memory 1))
      (import "" "uf" (func $f (param i32 i32 i32 i32) (result i32)))
      (func (export "run") (result i32)
        (call $f (i32.const 96) (i32.const 1) (i32.const 112) (i32.const 1))))
    (core instance $main (instantiate $Main
      (with "" (instance (export "mem" (memory $libc "mem")) (export "uf" (func $f'))))))
    (func (export "run") (result u32) (canon lift (core func $main "run"))))
  (instance $c (instantiate $C))
  (instance $d (instantiate $D (with "uf" (func $c "uf"))))
  (export "run" (func $d "run")))
