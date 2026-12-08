;; #600: an option<string> param and a string result, utf16 caller to utf8
;; callee. The string result routes the call to the return-area transcoding
;; adapter. The callee answers a one-byte string: o[0] + len(o) for some, "!"
;; for none. The caller returns 1000*len(result) + its first code unit.
;; some("CD"): "E" (67 + 2 = 69) -> 1069.
(component
  (component $C
    (core module $M
      (memory (export "mem") 1)
      (global $next (mut i32) (i32.const 1024))
      (func (export "realloc") (param $old i32) (param $osize i32) (param $align i32) (param $nsize i32) (result i32)
        (local $r i32)
        (global.set $next (i32.and (i32.add (global.get $next) (i32.const 7)) (i32.const -8)))
        (local.set $r (global.get $next))
        (global.set $next (i32.add (global.get $next) (local.get $nsize)))
        (if (i32.ne (local.get $old) (i32.const 0)) (then (memory.copy (local.get $r) (local.get $old) (local.get $osize))))
        (local.get $r))
      (func (export "take") (param $d i32) (param $op i32) (param $ol i32) (result i32)
        (i32.store8 (i32.const 512)
          (if (result i32) (local.get $d)
            (then (i32.add (i32.load8_u (local.get $op)) (local.get $ol)))
            (else (i32.const 33))))
        (i32.store (i32.const 600) (i32.const 512))
        (i32.store (i32.const 604) (i32.const 1))
        (i32.const 600)))
    (core instance $m (instantiate $M))
    (func (export "take") (param "o" (option string)) (result string)
      (canon lift (core func $m "take") string-encoding=utf8
        (memory (core memory $m "mem")) (realloc (core func $m "realloc")))))
  (component $D
    (import "take" (func $take (param "o" (option string)) (result string)))
    (core module $Libc
      (memory (export "mem") 1)
      (global $next (mut i32) (i32.const 1024))
      (func (export "realloc") (param $old i32) (param $osize i32) (param $align i32) (param $nsize i32) (result i32)
        (local $r i32)
        (global.set $next (i32.and (i32.add (global.get $next) (i32.const 7)) (i32.const -8)))
        (local.set $r (global.get $next))
        (global.set $next (i32.add (global.get $next) (local.get $nsize)))
        (if (i32.ne (local.get $old) (i32.const 0)) (then (memory.copy (local.get $r) (local.get $old) (local.get $osize))))
        (local.get $r))
      (data (i32.const 80) "C\00D\00"))
    (core instance $libc (instantiate $Libc))
    (core func $take' (canon lower (func $take) string-encoding=utf16
      (memory (core memory $libc "mem")) (realloc (core func $libc "realloc"))))
    (core module $Main
      (import "" "mem" (memory 1))
      (import "" "take" (func $take (param i32 i32 i32 i32)))
      (func (export "run") (result i32)
        (call $take (i32.const 1) (i32.const 80) (i32.const 2) (i32.const 512))
        (i32.add (i32.mul (i32.load (i32.const 516)) (i32.const 1000))
                 (i32.load16_u (i32.load (i32.const 512))))))
    (core instance $main (instantiate $Main
      (with "" (instance (export "mem" (memory $libc "mem")) (export "take" (func $take'))))))
    (func (export "run") (result u32) (canon lift (core func $main "run"))))
  (instance $c (instantiate $C))
  (instance $d (instantiate $D (with "take" (func $c "take"))))
  (export "run" (func $d "run")))
