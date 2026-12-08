;; #600: a top-level string followed by an option<string>, utf16 caller to
;; utf8 callee. Flat params: (s.ptr, s.len, o.disc, o.ptr, o.len). The second
;; string sits behind the option's discriminant, so it is not one of the
;; unconditional (ptr, len) pairs. The callee returns
;; s[0] + 256*len(s) + 65536*o[0] + 2^24*len(o), or 7 for none.
;; "AB", some("CD"): 65 + 512 + 67*65536 + 2*16777216 = 37945921.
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
      (func (export "take") (param $sp i32) (param $sl i32) (param $d i32) (param $op i32) (param $ol i32) (result i32)
        (if (i32.eqz (local.get $d)) (then (return (i32.const 7))))
        (i32.add
          (i32.add (i32.load8_u (local.get $sp)) (i32.mul (local.get $sl) (i32.const 256)))
          (i32.add (i32.mul (i32.load8_u (local.get $op)) (i32.const 65536))
                   (i32.mul (local.get $ol) (i32.const 16777216))))))
    (core instance $m (instantiate $M))
    (func (export "take") (param "s" string) (param "o" (option string)) (result u32)
      (canon lift (core func $m "take") string-encoding=utf8
        (memory (core memory $m "mem")) (realloc (core func $m "realloc")))))
  (component $D
    (import "take" (func $take (param "s" string) (param "o" (option string)) (result u32)))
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
      (data (i32.const 64) "A\00B\00")
      (data (i32.const 80) "C\00D\00"))
    (core instance $libc (instantiate $Libc))
    (core func $take' (canon lower (func $take) string-encoding=utf16
      (memory (core memory $libc "mem")) (realloc (core func $libc "realloc"))))
    (core module $Main
      (import "" "mem" (memory 1))
      (import "" "take" (func $take (param i32 i32 i32 i32 i32) (result i32)))
      (func (export "run") (result i32)
        (call $take (i32.const 64) (i32.const 2) (i32.const 1) (i32.const 80) (i32.const 2))))
    (core instance $main (instantiate $Main
      (with "" (instance (export "mem" (memory $libc "mem")) (export "take" (func $take'))))))
    (func (export "run") (result u32) (canon lift (core func $main "run"))))
  (instance $c (instantiate $C))
  (instance $d (instantiate $D (with "take" (func $c "take"))))
  (export "run" (func $d "run")))
