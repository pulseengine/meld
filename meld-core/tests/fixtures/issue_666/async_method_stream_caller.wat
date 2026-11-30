;; run: r(7).get(), drops the stream and returns status * 1000 + the stream handle.
;; Built with wit-component 0.263; custom sections stripped.
(component
  (type (;0;)
    (instance
      (export (;0;) "r" (type (sub resource)))
      (type (;1;) (own 0))
      (type (;2;) (func (param "v" u32) (result 1)))
      (export (;0;) "[constructor]r" (func (type 2)))
      (type (;3;) (borrow 0))
      (type (;4;) (stream u32))
      (type (;5;) (func async (param "self" 3) (result 4)))
      (export (;1;) "[method]r.get" (func (type 5)))
    )
  )
  (import "test:x/api" (instance (;0;) (type 0)))
  (core module (;0;)
    (type (;0;) (func (param i32) (result i32)))
    (type (;1;) (func (param i32 i32) (result i32)))
    (type (;2;) (func (param i32)))
    (type (;3;) (func (result i32)))
    (import "test:x/api" "[constructor]r" (func (;0;) (type 0) (param i32) (result i32)))
    (import "test:x/api" "[async-lower][method]r.get" (func (;1;) (type 1) (param i32 i32) (result i32)))
    (import "test:x/api" "[resource-drop]r" (func (;2;) (type 2) (param i32)))
    (import "test:x/api" "[stream-drop-readable-0][method]r.get" (func (;3;) (type 2) (param i32)))
    (memory (;0;) 1)
    (export "memory" (memory 0))
    (export "run" (func 4))
    (func (;4;) (type 3) (result i32)
      (local i32 i32)
      i32.const 7
      call 0
      local.set 0
      local.get 0
      i32.const 64
      call 1
      local.set 1
      local.get 0
      call 2
      i32.const 64
      i32.load
      call 3
      local.get 1
      i32.const 1000
      i32.mul
      i32.const 64
      i32.load
      i32.add
    )
  )
  (core module (;1;)
    (type (;0;) (func (param i32 i32) (result i32)))
    (table (;0;) 1 1 funcref)
    (export "0" (func 0))
    (export "$imports" (table 0))
    (func (;0;) (type 0) (param i32 i32) (result i32)
      local.get 0
      local.get 1
      i32.const 0
      call_indirect (type 0)
    )
  )
  (core instance (;0;) (instantiate 1))
  (alias export 0 "[constructor]r" (func (;0;)))
  (core func (;0;) (canon lower (func 0)))
  (alias core export 0 "0" (core func (;1;)))
  (alias export 0 "r" (type (;1;)))
  (core func (;2;) (canon resource.drop 1))
  (type (;2;) (stream u32))
  (core func (;3;) (canon stream.drop-readable 2))
  (core instance (;1;)
    (export "[constructor]r" (func 0))
    (export "[async-lower][method]r.get" (func 1))
    (export "[resource-drop]r" (func 2))
    (export "[stream-drop-readable-0][method]r.get" (func 3))
  )
  (core instance (;2;) (instantiate 0
      (with "test:x/api" (instance 1))
    )
  )
  (alias core export 2 "memory" (core memory (;0;)))
  (core module (;2;)
    (type (;0;) (func (param i32 i32) (result i32)))
    (import "actual" "0" (func (;0;) (type 0) (param i32 i32) (result i32)))
    (import "shim" "$imports" (table (;0;) 1 1 funcref))
    (elem (;0;) (i32.const 0) func 0)
  )
  (alias export 0 "[method]r.get" (func (;1;)))
  (core func (;4;) (canon lower (func 1) (memory 0) async))
  (core instance (;3;)
    (export "0" (func 4))
  )
  (core instance (;4;) (instantiate 2
      (with "actual" (instance 3))
      (with "shim" (instance 0))
    )
  )
  (type (;3;) (func (result u32)))
  (alias core export 2 "run" (core func (;5;)))
  (func (;2;) (type 3) (canon lift (core func 5)))
  (export (;3;) "run" (func 2))
)
