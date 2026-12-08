;; #514: the callee's realloc records every alignment it is asked for
;; (h = h*31 + align). `take` returns h*1000 + the sum of all inner elements.
;; The Canonical ABI asks for alignment 4 three times here (the outer array of
;; (ptr, len) pairs, then each inner list<u32>): h = 3972, sum = 15.
(component
  (component $C
    (core module $M
      (memory (export "mem") 1)
      (global $next (mut i32) (i32.const 1024))
      (global $h (mut i32) (i32.const 0))
      (func (export "realloc") (param $old i32) (param $osize i32) (param $align i32) (param $nsize i32) (result i32)
        (local $r i32)
        (global.set $h (i32.add (i32.mul (global.get $h) (i32.const 31)) (local.get $align)))
        (global.set $next (i32.and (i32.add (global.get $next) (i32.const 7)) (i32.const -8)))
        (local.set $r (global.get $next))
        (global.set $next (i32.add (global.get $next) (local.get $nsize)))
        (if (i32.ne (local.get $old) (i32.const 0)) (then (memory.copy (local.get $r) (local.get $old) (local.get $osize))))
        (local.get $r))
      (func (export "take") (param $p i32) (param $n i32) (result i32)
        (local $i i32) (local $j i32) (local $ip i32) (local $in i32) (local $s i32)
        (block $done (loop $l
          (br_if $done (i32.ge_u (local.get $i) (local.get $n)))
          (local.set $ip (i32.load (i32.add (local.get $p) (i32.mul (local.get $i) (i32.const 8)))))
          (local.set $in (i32.load offset=4 (i32.add (local.get $p) (i32.mul (local.get $i) (i32.const 8)))))
          (local.set $j (i32.const 0))
          (block $d2 (loop $l2
            (br_if $d2 (i32.ge_u (local.get $j) (local.get $in)))
            (local.set $s (i32.add (local.get $s) (i32.load (i32.add (local.get $ip) (i32.mul (local.get $j) (i32.const 4))))))
            (local.set $j (i32.add (local.get $j) (i32.const 1)))
            (br $l2)))
          (local.set $i (i32.add (local.get $i) (i32.const 1)))
          (br $l)))
        (i32.add (i32.mul (global.get $h) (i32.const 1000)) (local.get $s))))
    (core instance $m (instantiate $M))
    (func (export "take") (param "l" (list (list u32))) (result u32)
      (canon lift (core func $m "take") string-encoding=utf8
        (memory (core memory $m "mem")) (realloc (core func $m "realloc")))))
  (component $D
    (import "take" (func $take (param "l" (list (list u32))) (result u32)))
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
      (data (i32.const 64) "\60\00\00\00\02\00\00\00\70\00\00\00\03\00\00\00")
      (data (i32.const 96) "\01\00\00\00\02\00\00\00")
      (data (i32.const 112) "\03\00\00\00\04\00\00\00\05\00\00\00"))
    (core instance $libc (instantiate $Libc))
    (core func $take' (canon lower (func $take) string-encoding=utf8
      (memory (core memory $libc "mem")) (realloc (core func $libc "realloc"))))
    (core module $Main
      (import "" "mem" (memory 1))
      (import "" "take" (func $take (param i32 i32) (result i32)))
      (func (export "run") (result i32) (call $take (i32.const 64) (i32.const 2))))
    (core instance $main (instantiate $Main
      (with "" (instance (export "mem" (memory $libc "mem")) (export "take" (func $take'))))))
    (func (export "run") (result u32) (canon lift (core func $main "run"))))
  (instance $c (instantiate $C))
  (instance $d (instantiate $D (with "take" (func $c "take"))))
  (export "run" (func $d "run")))
