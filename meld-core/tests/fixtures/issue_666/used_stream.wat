;; api uses types.{s}, where s = stream<u32>: get: func() -> s
;; Built with wit-component 0.263 and wasm-tools compose; custom sections stripped.
(component
  (type (;0;)
    (instance
      (type (;0;) (stream u32))
      (export (;1;) "s" (type (eq 0)))
    )
  )
  (import "test:x/types" (instance (;0;) (type 0)))
  (component (;0;)
    (type (;0;)
      (instance
        (type (;0;) (stream u32))
        (export (;1;) "s" (type (eq 0)))
      )
    )
    (import "test:x/types" (instance (;0;) (type 0)))
    (alias export 0 "s" (type (;1;)))
    (type (;2;)
      (instance
        (alias outer 1 1 (type (;0;)))
        (export (;1;) "s" (type (eq 0)))
        (type (;2;) (func (result 1)))
        (export (;0;) "get" (func (type 2)))
      )
    )
    (import "test:x/api" (instance (;1;) (type 2)))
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
    (alias export 1 "get" (func (;0;)))
    (core func (;0;) (canon lower (func 0)))
    (alias export 0 "s" (type (;3;)))
    (core func (;1;) (canon stream.drop-readable 3))
    (core instance (;0;)
      (export "get" (func 0))
      (export "[stream-drop-readable-0]get" (func 1))
    )
    (core instance (;1;) (instantiate 0
        (with "test:x/api" (instance 0))
      )
    )
    (alias core export 1 "memory" (core memory (;0;)))
    (type (;4;) (func (result u32)))
    (alias core export 1 "run" (core func (;2;)))
    (func (;1;) (type 4) (canon lift (core func 2)))
    (export (;2;) "run" (func 1))
  )
  (component (;1;)
    (type (;0;)
      (instance
        (type (;0;) (stream u32))
        (export (;1;) "s" (type (eq 0)))
      )
    )
    (import "test:x/types" (instance (;0;) (type 0)))
    (core module (;0;)
      (type (;0;) (func (result i64)))
      (type (;1;) (func (param i32)))
      (type (;2;) (func (result i32)))
      (import "[export]test:x/api" "[stream-new-0]get" (func (;0;) (type 0) (result i64)))
      (import "[export]test:x/api" "[stream-drop-writable-0]get" (func (;1;) (type 1) (param i32)))
      (memory (;0;) 1)
      (export "memory" (memory 0))
      (export "test:x/api#get" (func 2))
      (func (;2;) (type 2) (result i32)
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
      )
    )
    (alias export 0 "s" (type (;1;)))
    (core func (;0;) (canon stream.new 1))
    (core func (;1;) (canon stream.drop-writable 1))
    (core instance (;0;)
      (export "[stream-new-0]get" (func 0))
      (export "[stream-drop-writable-0]get" (func 1))
    )
    (core instance (;1;) (instantiate 0
        (with "[export]test:x/api" (instance 0))
      )
    )
    (alias core export 1 "memory" (core memory (;0;)))
    (type (;2;) (func (result 1)))
    (alias core export 1 "test:x/api#get" (core func (;2;)))
    (func (;0;) (type 2) (canon lift (core func 2)))
    (component (;0;)
      (type (;0;) (stream u32))
      (import "import-type-s" (type (;1;) (eq 0)))
      (import "import-type-s0" (type (;2;) (eq 1)))
      (type (;3;) (func (result 2)))
      (import "import-func-get" (func (;0;) (type 3)))
      (export (;4;) "s" (type 1))
      (type (;5;) (func (result 4)))
      (export (;1;) "get" (func 0) (func (type 5)))
    )
    (instance (;1;) (instantiate 0
        (with "import-func-get" (func 0))
        (with "import-type-s" (type 1))
        (with "import-type-s0" (type 1))
      )
    )
    (export (;2;) "test:x/api" (instance 1))
  )
  (instance (;1;) (instantiate 1
      (with "test:x/types" (instance 0))
    )
  )
  (alias export 1 "test:x/api" (instance (;2;)))
  (instance (;3;) (instantiate 0
      (with "test:x/api" (instance 2))
      (with "test:x/types" (instance 0))
    )
  )
  (alias export 3 "run" (func (;0;)))
  (export (;1;) "run" (func 0))
)
