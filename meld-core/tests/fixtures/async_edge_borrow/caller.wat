;; wit-component 0.263 output (custom sections stripped) for:
;;   world b { import decoy; import api; export run: func() -> u32; }
;; `run` traps unless a decoy r(1).peek() gives 5001. It then makes the api
;; resources a = r(7) and b = r(8), with another decoy between, and returns
;; a.mix(5, b), or minus the call's status when that is not RETURNED (2).
(component
  (type (;0;)
    (instance
      (export (;0;) "r" (type (sub resource)))
      (type (;1;) (own 0))
      (type (;2;) (func (param "v" u32) (result 1)))
      (export (;0;) "[constructor]r" (func (type 2)))
      (type (;3;) (borrow 0))
      (type (;4;) (func (param "self" 3) (result u32)))
      (export (;1;) "[method]r.peek" (func (type 4)))
    )
  )
  (import "test:x/decoy" (instance (;0;) (type 0)))
  (type (;1;)
    (instance
      (export (;0;) "r" (type (sub resource)))
      (type (;1;) (own 0))
      (type (;2;) (func (param "v" u32) (result 1)))
      (export (;0;) "[constructor]r" (func (type 2)))
      (type (;3;) (borrow 0))
      (type (;4;) (func async (param "self" 3) (param "n" u32) (param "other" 3) (result u32)))
      (export (;1;) "[method]r.mix" (func (type 4)))
    )
  )
  (import "test:x/api" (instance (;1;) (type 1)))
  (core module (;0;)
    (type (;0;) (func (param i32) (result i32)))
    (type (;1;) (func (param i32 i32 i32 i32) (result i32)))
    (type (;2;) (func (result i32)))
    (import "test:x/decoy" "[constructor]r" (func (;0;) (type 0) (param i32) (result i32)))
    (import "test:x/decoy" "[method]r.peek" (func (;1;) (type 0) (param i32) (result i32)))
    (import "test:x/api" "[constructor]r" (func (;2;) (type 0) (param i32) (result i32)))
    (import "test:x/api" "[async-lower][method]r.mix" (func (;3;) (type 1) (param i32 i32 i32 i32) (result i32)))
    (memory (;0;) 1)
    (export "memory" (memory 0))
    (export "run" (func 4))
    (func (;4;) (type 2) (result i32)
      (local i32 i32 i32)
      i32.const 1
      call 0
      call 1
      i32.const 5001
      i32.ne
      if ;; label = @1
        unreachable
      end
      i32.const 7
      call 2
      local.set 0
      i32.const 2
      call 0
      drop
      i32.const 8
      call 2
      local.set 1
      local.get 0
      i32.const 5
      local.get 1
      i32.const 64
      call 3
      local.set 2
      local.get 2
      i32.const 2
      i32.eq
      if (result i32) ;; label = @1
        i32.const 64
        i32.load
      else
        i32.const 0
        local.get 2
        i32.sub
      end
    )
  )
  (core module (;1;)
    (type (;0;) (func (param i32 i32 i32 i32) (result i32)))
    (table (;0;) 1 1 funcref)
    (export "0" (func 0))
    (export "$imports" (table 0))
    (func (;0;) (type 0) (param i32 i32 i32 i32) (result i32)
      local.get 0
      local.get 1
      local.get 2
      local.get 3
      i32.const 0
      call_indirect (type 0)
    )
  )
  (core instance (;0;) (instantiate 1))
  (alias export 0 "[constructor]r" (func (;0;)))
  (core func (;0;) (canon lower (func 0)))
  (alias export 0 "[method]r.peek" (func (;1;)))
  (core func (;1;) (canon lower (func 1)))
  (core instance (;1;)
    (export "[constructor]r" (func 0))
    (export "[method]r.peek" (func 1))
  )
  (alias export 1 "[constructor]r" (func (;2;)))
  (core func (;2;) (canon lower (func 2)))
  (alias core export 0 "0" (core func (;3;)))
  (core instance (;2;)
    (export "[constructor]r" (func 2))
    (export "[async-lower][method]r.mix" (func 3))
  )
  (core instance (;3;) (instantiate 0
      (with "test:x/decoy" (instance 1))
      (with "test:x/api" (instance 2))
    )
  )
  (alias core export 3 "memory" (core memory (;0;)))
  (core module (;2;)
    (type (;0;) (func (param i32 i32 i32 i32) (result i32)))
    (import "actual" "0" (func (;0;) (type 0) (param i32 i32 i32 i32) (result i32)))
    (import "shim" "$imports" (table (;0;) 1 1 funcref))
    (elem (;0;) (i32.const 0) func 0)
  )
  (alias export 1 "[method]r.mix" (func (;3;)))
  (core func (;4;) (canon lower (func 3) (memory 0) async))
  (core instance (;4;)
    (export "0" (func 4))
  )
  (core instance (;5;) (instantiate 2
      (with "actual" (instance 4))
      (with "shim" (instance 0))
    )
  )
  (type (;2;) (func (result u32)))
  (alias core export 3 "run" (core func (;5;)))
  (func (;4;) (type 2) (canon lift (core func 5)))
  (export (;5;) "run" (func 4))
)
