;; #603 / #600: `uf(r: record { id: u32, name: string, tag: char }, l: list<string>)`
;; from a utf16 caller to a latin1+utf16 callee. Flat params: (id, name.ptr,
;; name.len, tag, l.ptr, l.len). name is "a", e-acute, euro sign; l is
;; [name, "z"]. The callee hashes id, tag and, for each of the three strings,
;; its length word and every byte of its own representation (mode 2: 0
;; utf8, 1 utf16, 2 latin1+utf16 with the tag bit).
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
      ;; hash one string: its length word, then every byte it occupies
      (func $str (param $p i32) (param $len i32)
        (local $n i32) (local $i i32)
        (call $mix (local.get $len))
        (local.set $n (i32.and (local.get $len) (i32.const 0x7fffffff)))
        (if (i32.or (i32.eq (i32.const 2) (i32.const 1))
                    (i32.and (i32.eq (i32.const 2) (i32.const 2))
                             (i32.shr_u (local.get $len) (i32.const 31))))
          (then (local.set $n (i32.shl (local.get $n) (i32.const 1)))))
        (block $done (loop $l
          (br_if $done (i32.ge_u (local.get $i) (local.get $n)))
          (call $mix (i32.load8_u (i32.add (local.get $p) (local.get $i))))
          (local.set $i (i32.add (local.get $i) (i32.const 1)))
          (br $l))))
      (func (export "uf") (param $id i32) (param $p i32) (param $len i32) (param $c i32)
                          (param $lp i32) (param $ln i32) (result i32)
        (local $i i32)
        (call $mix (local.get $id))
        (call $str (local.get $p) (local.get $len))
        (call $mix (local.get $c))
        (call $mix (local.get $ln))
        (block $done (loop $l
          (br_if $done (i32.ge_u (local.get $i) (local.get $ln)))
          (call $str
            (i32.load (i32.add (local.get $lp) (i32.shl (local.get $i) (i32.const 3))))
            (i32.load offset=4 (i32.add (local.get $lp) (i32.shl (local.get $i) (i32.const 3)))))
          (local.set $i (i32.add (local.get $i) (i32.const 1)))
          (br $l)))
        (global.get $h)))
    (core instance $m (instantiate $M))
    (type $R0 (record (field "id" u32) (field "name" string) (field "tag" char)))
    (export $R "r" (type $R0))
    (func (export "uf") (param "r" $R) (param "l" (list string)) (result u32)
      (canon lift (core func $m "uf") string-encoding=latin1+utf16
        (memory (core memory $m "mem")) (realloc (core func $m "realloc")))))
  (component $D
    (type $R0 (record (field "id" u32) (field "name" string) (field "tag" char)))
    (import "r" (type $R (eq $R0)))
    (import "uf" (func $f (param "r" $R) (param "l" (list string)) (result u32)))
    (core module $Libc
      (memory (export "mem") 1)
      (global $next (mut i32) (i32.const 1024))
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
      ;; name at 64, "z" at 80, the list [(64, NAME_LEN), (80, 1)] at 96
      (data (i32.const 64) "a\00\e9\00\ac\20")
      (data (i32.const 80) "z\00")
      (data (i32.const 96) "\40\00\00\00\03\00\00\00\50\00\00\00\01\00\00\00"))
    (core instance $libc (instantiate $Libc))
    (core func $f' (canon lower (func $f) string-encoding=utf16
      (memory (core memory $libc "mem")) (realloc (core func $libc "realloc"))))
    (core module $Main
      (import "" "mem" (memory 1))
      (import "" "uf" (func $f (param i32 i32 i32 i32 i32 i32) (result i32)))
      (func (export "run") (result i32)
        (call $f (i32.const 0xC0FFEE) (i32.const 64) (i32.load (i32.const 100)) (i32.const 0x1F680)
                 (i32.const 96) (i32.const 2))))
    (core instance $main (instantiate $Main
      (with "" (instance (export "mem" (memory $libc "mem")) (export "uf" (func $f'))))))
    (func (export "run") (result u32) (canon lift (core func $main "run"))))
  (instance $c (instantiate $C))
  (instance $d (instantiate $D (with "r" (type $c "r")) (with "uf" (func $c "uf"))))
  (export "run" (func $d "run")))
