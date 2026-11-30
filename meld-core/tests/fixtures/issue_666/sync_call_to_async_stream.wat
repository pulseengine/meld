;; get: async func() -> stream<u32>, called through a lowering without async.
;; Built with wit-component 0.263; custom sections stripped.
(component
  (component (;0;)
    (type (;0;)
      (instance
        (type (;0;) (stream u32))
        (type (;1;) (func async (result 0)))
        (export (;0;) "get" (func (type 1)))
      )
    )
    (import "test:x/api" (instance (;0;) (type 0)))
    (core module (;0;)
      (type (;0;) (func (result i32)))
      (type (;1;) (func (param i32)))
      (import "test:x/api" "get" (func (;0;) (type 0) (result i32)))
      (import "test:x/api" "[stream-drop-readable-0]get" (func (;1;) (type 1) (param i32)))
      (memory (;0;) 1)
      (export "memory" (memory 0))
      (export "run" (func 2))
      (func (;2;) (type 0) (result i32)
        (local i32)
        call 0
        local.set 0
        local.get 0
        call 1
        local.get 0
      )
    )
    (alias export 0 "get" (func (;0;)))
    (core func (;0;) (canon lower (func 0)))
    (type (;1;) (stream u32))
    (core func (;1;) (canon stream.drop-readable 1))
    (core instance (;0;)
      (export "get" (func 0))
      (export "[stream-drop-readable-0]get" (func 1))
    )
    (core instance (;1;) (instantiate 0
        (with "test:x/api" (instance 0))
      )
    )
    (alias core export 1 "memory" (core memory (;0;)))
    (type (;2;) (func (result u32)))
    (alias core export 1 "run" (core func (;2;)))
    (func (;1;) (type 2) (canon lift (core func 2)))
    (export (;2;) "run" (func 1))
  )
  (component (;1;)
    (core module (;0;)
      (type (;0;) (func (result i64)))
      (type (;1;) (func (param i32)))
      (type (;2;) (func (result i32)))
      (type (;3;) (func (param i32 i32 i32) (result i32)))
      (import "[export]test:x/api" "[stream-new-0]get" (func (;0;) (type 0) (result i64)))
      (import "[export]test:x/api" "[stream-drop-writable-0]get" (func (;1;) (type 1) (param i32)))
      (import "[export]test:x/api" "[task-return]get" (func (;2;) (type 1) (param i32)))
      (memory (;0;) 1)
      (export "memory" (memory 0))
      (export "[async-lift]test:x/api#get" (func 3))
      (export "[callback][async-lift]test:x/api#get" (func 4))
      (func (;3;) (type 2) (result i32)
        (local i64)
        call 0
        drop
        call 0
        local.set 0
        local.get 0
        i64.const 32
        i64.shr_u
        i32.wrap_i64
        call 1
        local.get 0
        i32.wrap_i64
        call 2
        i32.const 0
      )
      (func (;4;) (type 3) (param i32 i32 i32) (result i32)
        i32.const 0
      )
    )
    (type (;0;) (stream u32))
    (core func (;0;) (canon stream.new 0))
    (core func (;1;) (canon stream.drop-writable 0))
    (core func (;2;) (canon task.return (result 0)))
    (core instance (;0;)
      (export "[stream-new-0]get" (func 0))
      (export "[stream-drop-writable-0]get" (func 1))
      (export "[task-return]get" (func 2))
    )
    (core instance (;1;) (instantiate 0
        (with "[export]test:x/api" (instance 0))
      )
    )
    (alias core export 1 "memory" (core memory (;0;)))
    (type (;1;) (func async (result 0)))
    (alias core export 1 "[async-lift]test:x/api#get" (core func (;3;)))
    (alias core export 1 "[callback][async-lift]test:x/api#get" (core func (;4;)))
    (func (;0;) (type 1) (canon lift (core func 3) async (callback 4)))
    (component (;0;)
      (type (;0;) (stream u32))
      (type (;1;) (func async (result 0)))
      (import "import-func-get" (func (;0;) (type 1)))
      (type (;2;) (stream u32))
      (type (;3;) (func async (result 2)))
      (export (;1;) "get" (func 0) (func (type 3)))
    )
    (instance (;0;) (instantiate 0
        (with "import-func-get" (func 0))
      )
    )
    (export (;1;) "test:x/api" (instance 0))
  )
  (instance (;0;) (instantiate 1))
  (alias export 0 "test:x/api" (instance (;1;)))
  (instance (;2;) (instantiate 0
      (with "test:x/api" (instance 1))
    )
  )
  (alias export 2 "run" (func (;0;)))
  (export (;1;) "run" (func 0))
)
