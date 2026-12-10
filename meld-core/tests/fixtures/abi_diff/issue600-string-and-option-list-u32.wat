;; #600: f(s: string, o: option<list<u32>>), utf16 caller to utf8 callee.
;; s = "AB", o = some([7, 9]). The callee returns 100000 * (utf8 byte length
;; of s) + the sum of o's elements: 200016. The option's list is not one of
;; the unconditional (ptr, len) pairs, so the single-string transcoder on
;; c472fb2 forwarded its pointer raw into the callee's memory under --memory
;; multi (a wrong answer). It is now refused under both strategies.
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
      (func (export "take") (param $sp i32) (param $sl i32) (param $d i32) (param $lp i32) (param $ln i32) (result i32)
        (local $i i32) (local $s i32)
        (if (local.get $d) (then
          (block $done (loop $l
            (br_if $done (i32.ge_u (local.get $i) (local.get $ln)))
            (local.set $s (i32.add (local.get $s) (i32.load (i32.add (local.get $lp) (i32.mul (local.get $i) (i32.const 4))))))
            (local.set $i (i32.add (local.get $i) (i32.const 1)))
            (br $l)))))
        (i32.add (i32.mul (local.get $sl) (i32.const 100000)) (local.get $s))))
    (core instance $m (instantiate $M))
    (func (export "take") (param "s" string) (param "o" (option (list u32))) (result u32)
      (canon lift (core func $m "take") string-encoding=utf8
        (memory (core memory $m "mem")) (realloc (core func $m "realloc")))))
  (component $D
    (import "take" (func $take (param "s" string) (param "o" (option (list u32))) (result u32)))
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
      ;; "AB" in utf16 at 64; [7, 9] at 96
      (data (i32.const 64) "A\00B\00")
      (data (i32.const 96) "\07\00\00\00\09\00\00\00"))
    (core instance $libc (instantiate $Libc))
    (core func $take' (canon lower (func $take) string-encoding=utf16
      (memory (core memory $libc "mem")) (realloc (core func $libc "realloc"))))
    (core module $Main
      (import "" "mem" (memory 1))
      (import "" "take" (func $take (param i32 i32 i32 i32 i32) (result i32)))
      (func (export "run") (result i32)
        (call $take (i32.const 64) (i32.const 2) (i32.const 1) (i32.const 96) (i32.const 2))))
    (core instance $main (instantiate $Main
      (with "" (instance (export "mem" (memory $libc "mem")) (export "take" (func $take'))))))
    (func (export "run") (result u32) (canon lift (core func $main "run"))))
  (instance $c (instantiate $C))
  (instance $d (instantiate $D (with "take" (func $c "take"))))
  (export "run" (func $d "run")))
