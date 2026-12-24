/-!
Regression tests for upstream Lean bugs that this repository met. A bug that is still
present is recorded with its failure under `#guard_msgs`.
-/

/-! `cbv` reduces `if True` to a well-typed proof. -/

example : (if True then 0 else 1 : Nat) = 0 := by
  cbv
