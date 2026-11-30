;; wit-component 0.263 output (custom sections stripped) for:
;;   interface decoy { resource r { constructor(v: u32); peek: func() -> u32; } }
;;   interface api { resource r { constructor(v: u32);
;;     mix: async func(n: u32, other: borrow<r>) -> u32; } }
;;   world a { export decoy; export api; }
;; A decoy `r` has representation v + 5000, which `peek` returns; an api `r` has
;; v + 1000. `mix` returns
;; self * 10000 + other + n, where self and other are representations.
(component
  (core module (;0;)
    (type (;0;) (func (param i32) (result i32)))
    (type (;1;) (func (param i32)))
    (type (;2;) (func (param i32 i32 i32) (result i32)))
    (import "[export]test:x/decoy" "[resource-new]r" (func (;0;) (type 0) (param i32) (result i32)))
    (import "[export]test:x/api" "[resource-new]r" (func (;1;) (type 0) (param i32) (result i32)))
    (import "[export]test:x/api" "[task-return][method]r.mix" (func (;2;) (type 1) (param i32)))
    (memory (;0;) 1)
    (export "memory" (memory 0))
    (export "test:x/decoy#[constructor]r" (func 3))
    (export "test:x/decoy#[method]r.peek" (func 4))
    (export "test:x/api#[constructor]r" (func 5))
    (export "[async-lift]test:x/api#[method]r.mix" (func 6))
    (export "[callback][async-lift]test:x/api#[method]r.mix" (func 7))
    (func (;3;) (type 0) (param i32) (result i32)
      local.get 0
      i32.const 5000
      i32.add
      call 0
    )
    (func (;4;) (type 0) (param i32) (result i32)
      local.get 0
    )
    (func (;5;) (type 0) (param i32) (result i32)
      local.get 0
      i32.const 1000
      i32.add
      call 1
    )
    (func (;6;) (type 2) (param i32 i32 i32) (result i32)
      local.get 0
      i32.const 10000
      i32.mul
      local.get 2
      local.get 1
      i32.add
      i32.add
      call 2
      i32.const 0
    )
    (func (;7;) (type 2) (param i32 i32 i32) (result i32)
      i32.const 0
    )
  )
  (type (;0;) (resource (rep i32)))
  (type (;1;) (resource (rep i32)))
  (core func (;0;) (canon resource.new 0))
  (core instance (;0;)
    (export "[resource-new]r" (func 0))
  )
  (core func (;1;) (canon resource.new 1))
  (core func (;2;) (canon task.return (result u32)))
  (core instance (;1;)
    (export "[resource-new]r" (func 1))
    (export "[task-return][method]r.mix" (func 2))
  )
  (core instance (;2;) (instantiate 0
      (with "[export]test:x/decoy" (instance 0))
      (with "[export]test:x/api" (instance 1))
    )
  )
  (alias core export 2 "memory" (core memory (;0;)))
  (type (;2;) (own 0))
  (type (;3;) (func (param "v" u32) (result 2)))
  (alias core export 2 "test:x/decoy#[constructor]r" (core func (;3;)))
  (func (;0;) (type 3) (canon lift (core func 3)))
  (type (;4;) (borrow 0))
  (type (;5;) (func (param "self" 4) (result u32)))
  (alias core export 2 "test:x/decoy#[method]r.peek" (core func (;4;)))
  (func (;1;) (type 5) (canon lift (core func 4)))
  (component (;0;)
    (import "import-type-r" (type (;0;) (sub resource)))
    (type (;1;) (own 0))
    (type (;2;) (func (param "v" u32) (result 1)))
    (import "import-constructor-r" (func (;0;) (type 2)))
    (type (;3;) (borrow 0))
    (type (;4;) (func (param "self" 3) (result u32)))
    (import "import-method-r-peek" (func (;1;) (type 4)))
    (export (;5;) "r" (type 0))
    (type (;6;) (own 5))
    (type (;7;) (func (param "v" u32) (result 6)))
    (export (;2;) "[constructor]r" (func 0) (func (type 7)))
    (type (;8;) (borrow 5))
    (type (;9;) (func (param "self" 8) (result u32)))
    (export (;3;) "[method]r.peek" (func 1) (func (type 9)))
  )
  (instance (;0;) (instantiate 0
      (with "import-constructor-r" (func 0))
      (with "import-method-r-peek" (func 1))
      (with "import-type-r" (type 0))
    )
  )
  (export (;1;) "test:x/decoy" (instance 0))
  (type (;6;) (own 1))
  (type (;7;) (func (param "v" u32) (result 6)))
  (alias core export 2 "test:x/api#[constructor]r" (core func (;5;)))
  (func (;2;) (type 7) (canon lift (core func 5)))
  (type (;8;) (borrow 1))
  (type (;9;) (func async (param "self" 8) (param "n" u32) (param "other" 8) (result u32)))
  (alias core export 2 "[async-lift]test:x/api#[method]r.mix" (core func (;6;)))
  (alias core export 2 "[callback][async-lift]test:x/api#[method]r.mix" (core func (;7;)))
  (func (;3;) (type 9) (canon lift (core func 6) async (callback 7)))
  (component (;1;)
    (import "import-type-r" (type (;0;) (sub resource)))
    (type (;1;) (own 0))
    (type (;2;) (func (param "v" u32) (result 1)))
    (import "import-constructor-r" (func (;0;) (type 2)))
    (type (;3;) (borrow 0))
    (type (;4;) (func async (param "self" 3) (param "n" u32) (param "other" 3) (result u32)))
    (import "import-method-r-mix" (func (;1;) (type 4)))
    (export (;5;) "r" (type 0))
    (type (;6;) (own 5))
    (type (;7;) (func (param "v" u32) (result 6)))
    (export (;2;) "[constructor]r" (func 0) (func (type 7)))
    (type (;8;) (borrow 5))
    (type (;9;) (func async (param "self" 8) (param "n" u32) (param "other" 8) (result u32)))
    (export (;3;) "[method]r.mix" (func 1) (func (type 9)))
  )
  (instance (;2;) (instantiate 1
      (with "import-constructor-r" (func 2))
      (with "import-method-r-mix" (func 3))
      (with "import-type-r" (type 1))
    )
  )
  (export (;3;) "test:x/api" (instance 2))
)
