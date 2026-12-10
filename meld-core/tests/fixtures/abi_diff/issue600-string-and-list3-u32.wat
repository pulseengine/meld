;; #600: f(s: string, l: list<list<list<u32>>>), utf8 caller to utf16 callee:
;; fused --memory multi gave 0 at 2d928b3, an earlier head of this branch (unfused 16);
;; refused on c472fb2 and again now.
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
      (func $l1 (param $p i32) (param $n i32) (result i32)
        (local $i i32) (local $s i32)
        (block $d (loop $l
          (br_if $d (i32.ge_u (local.get $i) (local.get $n)))
          (local.set $s (i32.add (local.get $s) (i32.load (i32.add (local.get $p) (i32.shl (local.get $i) (i32.const 2))))))
          (local.set $i (i32.add (local.get $i) (i32.const 1)))
          (br $l)))
        (local.get $s))
      (func $l2 (param $p i32) (param $n i32) (result i32)
        (local $i i32) (local $s i32) (local $e i32)
        (block $d (loop $l
          (br_if $d (i32.ge_u (local.get $i) (local.get $n)))
          (local.set $e (i32.add (local.get $p) (i32.shl (local.get $i) (i32.const 3))))
          (local.set $s (i32.add (local.get $s) (call $l1 (i32.load (local.get $e)) (i32.load offset=4 (local.get $e)))))
          (local.set $i (i32.add (local.get $i) (i32.const 1)))
          (br $l)))
        (local.get $s))
      (func (export "take") (param $sp i32) (param $sl i32) (param $p i32) (param $n i32) (result i32)
        (local $i i32) (local $s i32) (local $e i32)
        (block $d (loop $l
          (br_if $d (i32.ge_u (local.get $i) (local.get $n)))
          (local.set $e (i32.add (local.get $p) (i32.shl (local.get $i) (i32.const 3))))
          (local.set $s (i32.add (local.get $s) (call $l2 (i32.load (local.get $e)) (i32.load offset=4 (local.get $e)))))
          (local.set $i (i32.add (local.get $i) (i32.const 1)))
          (br $l)))
        (local.get $s)))
    (core instance $m (instantiate $M))
    (func (export "take") (param "s" string) (param "l" (list (list (list u32)))) (result u32)
      (canon lift (core func $m "take") string-encoding=utf16
        (memory (core memory $m "mem")) (realloc (core func $m "realloc")))))
  (component $D
    (import "take" (func $take (param "s" string) (param "l" (list (list (list u32)))) (result u32)))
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
      ;; outer [ (96, 1) ] at 64; middle [ (112, 2) ] at 96; inner [7, 9] at 112
      (data (i32.const 64) "\60\00\00\00\01\00\00\00")
      (data (i32.const 96) "\70\00\00\00\02\00\00\00")
      (data (i32.const 112) "\07\00\00\00\09\00\00\00") (data (i32.const 200) "hi"))
    (core instance $libc (instantiate $Libc))
    (core func $take' (canon lower (func $take) string-encoding=utf8
      (memory (core memory $libc "mem")) (realloc (core func $libc "realloc"))))
    (core module $Main
      (import "" "mem" (memory 1))
      (import "" "take" (func $take (param i32 i32 i32 i32) (result i32)))
      (func (export "run") (result i32) (call $take (i32.const 200) (i32.const 2) (i32.const 64) (i32.const 1))))
    (core instance $main (instantiate $Main
      (with "" (instance (export "mem" (memory $libc "mem")) (export "take" (func $take'))))))
    (func (export "run") (result u32) (canon lift (core func $main "run"))))
  (instance $c (instantiate $C))
  (instance $d (instantiate $D (with "take" (func $c "take"))))
  (export "run" (func $d "run")))
