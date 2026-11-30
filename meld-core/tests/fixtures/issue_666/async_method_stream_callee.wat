;; interface api { resource r { constructor(v: u32); get: async func() -> stream<u32>; } }. An r has representation v + 1000; get traps unless self is 1007.
;; Built with wit-component 0.263; custom sections stripped.
(component
  (core module (;0;)
    (type (;0;) (func (param i32) (result i32)))
    (type (;1;) (func (result i64)))
    (type (;2;) (func (param i32)))
    (type (;3;) (func (param i32 i32 i32) (result i32)))
    (import "[export]test:x/api" "[resource-new]r" (func (;0;) (type 0) (param i32) (result i32)))
    (import "[export]test:x/api" "[stream-new-0][method]r.get" (func (;1;) (type 1) (result i64)))
    (import "[export]test:x/api" "[stream-drop-writable-0][method]r.get" (func (;2;) (type 2) (param i32)))
    (import "[export]test:x/api" "[task-return][method]r.get" (func (;3;) (type 2) (param i32)))
    (memory (;0;) 1)
    (export "memory" (memory 0))
    (export "test:x/api#[constructor]r" (func 4))
    (export "[async-lift]test:x/api#[method]r.get" (func 5))
    (export "[callback][async-lift]test:x/api#[method]r.get" (func 6))
    (func (;4;) (type 0) (param i32) (result i32)
      local.get 0
      i32.const 1000
      i32.add
      call 0
    )
    (func (;5;) (type 0) (param i32) (result i32)
      (local i64)
      local.get 0
      i32.const 1007
      i32.ne
      if ;; label = @1
        unreachable
      end
      call 1
      local.set 1
      local.get 1
      i64.const 32
      i64.shr_u
      i32.wrap_i64
      call 2
      local.get 1
      i32.wrap_i64
      call 3
      i32.const 0
    )
    (func (;6;) (type 3) (param i32 i32 i32) (result i32)
      i32.const 0
    )
  )
  (type (;0;) (resource (rep i32)))
  (core func (;0;) (canon resource.new 0))
  (type (;1;) (stream u32))
  (core func (;1;) (canon stream.new 1))
  (core func (;2;) (canon stream.drop-writable 1))
  (core func (;3;) (canon task.return (result 1)))
  (core instance (;0;)
    (export "[resource-new]r" (func 0))
    (export "[stream-new-0][method]r.get" (func 1))
    (export "[stream-drop-writable-0][method]r.get" (func 2))
    (export "[task-return][method]r.get" (func 3))
  )
  (core instance (;1;) (instantiate 0
      (with "[export]test:x/api" (instance 0))
    )
  )
  (alias core export 1 "memory" (core memory (;0;)))
  (type (;2;) (own 0))
  (type (;3;) (func (param "v" u32) (result 2)))
  (alias core export 1 "test:x/api#[constructor]r" (core func (;4;)))
  (func (;0;) (type 3) (canon lift (core func 4)))
  (type (;4;) (borrow 0))
  (type (;5;) (func async (param "self" 4) (result 1)))
  (alias core export 1 "[async-lift]test:x/api#[method]r.get" (core func (;5;)))
  (alias core export 1 "[callback][async-lift]test:x/api#[method]r.get" (core func (;6;)))
  (func (;1;) (type 5) (canon lift (core func 5) async (callback 6)))
  (component (;0;)
    (import "import-type-r" (type (;0;) (sub resource)))
    (type (;1;) (own 0))
    (type (;2;) (func (param "v" u32) (result 1)))
    (import "import-constructor-r" (func (;0;) (type 2)))
    (type (;3;) (borrow 0))
    (type (;4;) (stream u32))
    (type (;5;) (func async (param "self" 3) (result 4)))
    (import "import-method-r-get" (func (;1;) (type 5)))
    (export (;6;) "r" (type 0))
    (type (;7;) (own 6))
    (type (;8;) (func (param "v" u32) (result 7)))
    (export (;2;) "[constructor]r" (func 0) (func (type 8)))
    (type (;9;) (borrow 6))
    (type (;10;) (stream u32))
    (type (;11;) (func async (param "self" 9) (result 10)))
    (export (;3;) "[method]r.get" (func 1) (func (type 11)))
  )
  (instance (;0;) (instantiate 0
      (with "import-constructor-r" (func 0))
      (with "import-method-r-get" (func 1))
      (with "import-type-r" (type 0))
    )
  )
  (export (;1;) "test:x/api" (instance 0))
)
