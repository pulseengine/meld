;; #517, nested discriminant: `variant k { a(u64), b(option<string>) }`
;; flattens to (i32, i64, i32, i32). The option's own discriminant shares the
;; first payload slot with the u64 and is i64. `run` passes b(some("hi")),
;; b(none) and a(0x5_0000_0001) and adds the answers. The a-case value has 1 in
;; its low half: read as an option discriminant it would say "some".
;; b(some): 1000*len + sum of bytes; b(none): 7; a: low + high half.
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
      (func (export "take") (param $d i32) (param $x i64) (param $p i32) (param $n i32) (result i32)
        (local $j i32) (local $s i32)
        (if (i32.eqz (local.get $d))
          (then (return (i32.add (i32.wrap_i64 (local.get $x))
                                 (i32.wrap_i64 (i64.shr_u (local.get $x) (i64.const 32)))))))
        (if (i32.eqz (i32.wrap_i64 (local.get $x)))
          (then (return (i32.const 7))))
        (local.set $s (i32.mul (local.get $n) (i32.const 1000)))
        (block $d2 (loop $l2
          (br_if $d2 (i32.ge_u (local.get $j) (local.get $n)))
          (local.set $s (i32.add (local.get $s) (i32.load8_u (i32.add (local.get $p) (local.get $j)))))
          (local.set $j (i32.add (local.get $j) (i32.const 1)))
          (br $l2)))
        (local.get $s)))
    (core instance $m (instantiate $M))
    (type $K0 (variant (case "a" u64) (case "b" (option string))))
    (export $K "k" (type $K0))
    (func (export "take") (param "x" $K) (result u32)
      (canon lift (core func $m "take") string-encoding=utf8
        (memory (core memory $m "mem")) (realloc (core func $m "realloc")))))
  (component $D
    (type $K0 (variant (case "a" u64) (case "b" (option string))))
    (import "k" (type $K (eq $K0)))
    (import "take" (func $take (param "x" $K) (result u32)))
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
      (data (i32.const 96) "hi"))
    (core instance $libc (instantiate $Libc))
    (core func $take' (canon lower (func $take) string-encoding=utf8
      (memory (core memory $libc "mem")) (realloc (core func $libc "realloc"))))
    (core module $Main
      (import "" "mem" (memory 1))
      (import "" "take" (func $take (param i32 i64 i32 i32) (result i32)))
      (func (export "run") (result i32)
        (i32.add
          (i32.add
            (call $take (i32.const 1) (i64.const 1) (i32.const 96) (i32.const 2))
            (call $take (i32.const 1) (i64.const 0) (i32.const 0) (i32.const 0)))
          (call $take (i32.const 0) (i64.const 0x500000001) (i32.const 0) (i32.const 0)))))
    (core instance $main (instantiate $Main
      (with "" (instance (export "mem" (memory $libc "mem")) (export "take" (func $take'))))))
    (func (export "run") (result u32) (canon lift (core func $main "run"))))
  (instance $c (instantiate $C))
  (instance $d (instantiate $D (with "k" (type $c "k")) (with "take" (func $c "take"))))
  (export "run" (func $d "run")))
