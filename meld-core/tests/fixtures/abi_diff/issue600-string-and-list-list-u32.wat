;; #600: f(s: string, l: list<list<u32>>), utf8 caller to utf16 callee. The string
;; selects the transcoding copy step, which did not follow the inner lists:
;; fused --memory multi gave 66000 at 2d928b3, an earlier head of this branch (unfused 63554015);
;; refused on c472fb2 and again now.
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
      (func (export "take") (param $sp i32) (param $sl i32) (param $p i32) (param $n i32) (result i32)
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
    (func (export "take") (param "s" string) (param "l" (list (list u32))) (result u32)
      (canon lift (core func $m "take") string-encoding=utf16
        (memory (core memory $m "mem")) (realloc (core func $m "realloc")))))
  (component $D
    (import "take" (func $take (param "s" string) (param "l" (list (list u32))) (result u32)))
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
      (data (i32.const 112) "\03\00\00\00\04\00\00\00\05\00\00\00") (data (i32.const 200) "hi"))
    (core instance $libc (instantiate $Libc))
    (core func $take' (canon lower (func $take) string-encoding=utf8
      (memory (core memory $libc "mem")) (realloc (core func $libc "realloc"))))
    (core module $Main
      (import "" "mem" (memory 1))
      (import "" "take" (func $take (param i32 i32 i32 i32) (result i32)))
      (func (export "run") (result i32) (call $take (i32.const 200) (i32.const 2) (i32.const 64) (i32.const 2))))
    (core instance $main (instantiate $Main
      (with "" (instance (export "mem" (memory $libc "mem")) (export "take" (func $take'))))))
    (func (export "run") (result u32) (canon lift (core func $main "run"))))
  (instance $c (instantiate $C))
  (instance $d (instantiate $D (with "take" (func $c "take"))))
  (export "run" (func $d "run")))
