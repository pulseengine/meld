;; The only stream type is declared in an instance type inside the instance
;; type of `h`. A's `get` returns a stream that it gets from `h.mk`, so neither
;; component uses a stream built-in. The test also uses this file with u32 in
;; place of the stream.
(component
  (component $A
    (type $H (instance
      (type $N (instance (type $s (stream u32)) (export "s" (type (eq $s)))))
      (export "n" (instance (type $N)))
      (alias export 0 "s" (type $s2))
      (export "t" (type (eq $s2)))
      (type $f (func (result $s2)))
      (export "mk" (func (type $f)))))
    (import "h" (instance $h (type $H)))
    (alias export $h "t" (type $t))
    (alias export $h "mk" (func $mk))
    (core func $lowered (canon lower (func $mk)))
    (core module $m
      (import "h" "mk" (func $mk (result i32)))
      (func (export "get") (result i32) (call $mk)))
    (core instance $hi (export "mk" (func $lowered)))
    (core instance $i (instantiate $m (with "h" (instance $hi))))
    (func $get (result $t) (canon lift (core func $i "get")))
    (export "get" (func $get)))
  (component $B
    (type $H (instance
      (type $N (instance (type $s (stream u32)) (export "s" (type (eq $s)))))
      (export "n" (instance (type $N)))
      (alias export 0 "s" (type $s2))
      (export "t" (type (eq $s2)))))
    (import "h" (instance $h (type $H)))
    (alias export $h "t" (type $t))
    (import "get" (func $get (result $t)))
    (core func $get (canon lower (func $get)))
    (core module $m
      (import "a" "get" (func $get (result i32)))
      (func (export "run") (result i32) (call $get)))
    (core instance $a (export "get" (func $get)))
    (core instance $i (instantiate $m (with "a" (instance $a))))
    (func $run (result u32) (canon lift (core func $i "run")))
    (export "run" (func $run)))
  (type $HH (instance
      (type $N (instance (type $s (stream u32)) (export "s" (type (eq $s)))))
      (export "n" (instance (type $N)))
      (alias export 0 "s" (type $s2))
      (export "t" (type (eq $s2)))
      (type $f (func (result $s2)))
      (export "mk" (func (type $f)))))
  (import "h" (instance $h (type $HH)))
  (instance $a (instantiate $A (with "h" (instance $h))))
  (instance $b (instantiate $B (with "h" (instance $h)) (with "get" (func $a "get"))))
  (export "run" (func $b "run")))
