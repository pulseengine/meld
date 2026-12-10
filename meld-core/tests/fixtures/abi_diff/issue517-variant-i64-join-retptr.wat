;; #517, retptr route: the call returns tuple<u32, u32> (answer, 7) through the
;; return area. `variant j { a(u64), b(list<string>) }` flattens to (i32, i64, i32):
;; the payload's first slot joins u64 with the list pointer and is i64. `run`
;; passes b(["hi", "yo!"]) and then a(0x5_0000_0040) and adds both tuples.
;; b: 100000*count + 1000*(sum of lengths) + (sum of bytes); a: low + high half.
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
      (func $inner (param $d i32) (param $x i64) (param $n i32) (result i32)
        (local $p i32) (local $i i32) (local $j i32) (local $ip i32) (local $in i32) (local $s i32)
        (if (i32.eqz (local.get $d))
          (then (return (i32.add (i32.wrap_i64 (local.get $x))
                                 (i32.wrap_i64 (i64.shr_u (local.get $x) (i64.const 32)))))))
        (local.set $p (i32.wrap_i64 (local.get $x)))
        (local.set $s (i32.mul (local.get $n) (i32.const 100000)))
        (block $done (loop $l
          (br_if $done (i32.ge_u (local.get $i) (local.get $n)))
          (local.set $ip (i32.load (i32.add (local.get $p) (i32.mul (local.get $i) (i32.const 8)))))
          (local.set $in (i32.load offset=4 (i32.add (local.get $p) (i32.mul (local.get $i) (i32.const 8)))))
          (local.set $s (i32.add (local.get $s) (i32.mul (local.get $in) (i32.const 1000))))
          (local.set $j (i32.const 0))
          (block $d2 (loop $l2
            (br_if $d2 (i32.ge_u (local.get $j) (local.get $in)))
            (local.set $s (i32.add (local.get $s) (i32.load8_u (i32.add (local.get $ip) (local.get $j)))))
            (local.set $j (i32.add (local.get $j) (i32.const 1)))
            (br $l2)))
          (local.set $i (i32.add (local.get $i) (i32.const 1)))
          (br $l)))
        (local.get $s))
      (func (export "take") (param i32 i64 i32) (result i32)
        (i32.store (i32.const 600) (call $inner (local.get 0) (local.get 1) (local.get 2)))
        (i32.store (i32.const 604) (i32.const 7))
        (i32.const 600)))
    (core instance $m (instantiate $M))
    (type $J0 (variant (case "a" u64) (case "b" (list string))))
    (export $J "j" (type $J0))
    (func (export "take") (param "x" $J) (result (tuple u32 u32))
      (canon lift (core func $m "take") string-encoding=utf8
        (memory (core memory $m "mem")) (realloc (core func $m "realloc")))))
  (component $D
    (type $J0 (variant (case "a" u64) (case "b" (list string))))
    (import "j" (type $J (eq $J0)))
    (import "take" (func $take (param "x" $J) (result (tuple u32 u32))))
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
      (data (i32.const 64) "\60\00\00\00\02\00\00\00\68\00\00\00\03\00\00\00")
      (data (i32.const 96) "hi")
      (data (i32.const 104) "yo!"))
    (core instance $libc (instantiate $Libc))
    (core func $take' (canon lower (func $take) string-encoding=utf8
      (memory (core memory $libc "mem")) (realloc (core func $libc "realloc"))))
    (core module $Main
      (import "" "mem" (memory 1))
      (import "" "take" (func $take (param i32 i64 i32 i32)))
      (func (export "run") (result i32)
        (local $r i32)
        (call $take (i32.const 1) (i64.const 64) (i32.const 2) (i32.const 512))
        (local.set $r (i32.add (i32.load (i32.const 512)) (i32.load (i32.const 516))))
        (call $take (i32.const 0) (i64.const 0x500000040) (i32.const 0) (i32.const 512))
        (i32.add (local.get $r) (i32.add (i32.load (i32.const 512)) (i32.load (i32.const 516))))))
    (core instance $main (instantiate $Main
      (with "" (instance (export "mem" (memory $libc "mem")) (export "take" (func $take'))))))
    (func (export "run") (result u32) (canon lift (core func $main "run"))))
  (instance $c (instantiate $C))
  (instance $d (instantiate $D (with "j" (type $c "j")) (with "take" (func $c "take"))))
  (export "run" (func $d "run")))
