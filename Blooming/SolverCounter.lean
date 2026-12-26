import SolverSpace

namespace Bridge.Workspace
open Complexity ConvexUnfolding GateInit

abbrev counter (n i : ℕ) : Word := Controller.field n i
def emptyCounter (w : Word) : Bool := SourceSpace.zero w
def decrement (w : Word) : Word := SourceSpace.pred w

theorem emptyCounter_poly : PolyTime (fun w => [emptyCounter w]) :=
  eq_poly polyTime_id (repeat_poly false polyTime_id)

theorem decrement_poly : PolyTime decrement := SourceSpace.pred_poly polyTime_id

theorem counter_length (n i : ℕ) : (counter n i).length = n := Controller.length_field n i

theorem counter_value {n i : ℕ} (h : i < 2^n) : Controller.value (counter n i) = i :=
  Controller.value_field n i h

theorem counter_bound (w : Word) : Controller.value w < 2^w.length :=
  Controller.value_bound w

theorem counter_roundtrip (w : Word) : w = counter w.length (Controller.value w) := by
  rw [counter,GateInit.conv,GateInit.field_value]

theorem emptyCounter_ok (w : Word) : emptyCounter w = true ↔ Controller.value w = 0 := by
  rw [emptyCounter,SourceSpace.zero,decide_eq_true_eq,← field_zero]
  constructor
  · intro e
    exact (congrArg Controller.value e).trans (counter_value (Nat.two_pow_pos _))
  · intro e
    exact (counter_roundtrip w).trans (by rw [e])

theorem emptyCounter_eq (w : Word) : emptyCounter w = decide (Controller.value w = 0) := by
  rw [Bool.eq_iff_iff,emptyCounter_ok,decide_eq_true_eq]

theorem decrement_eq (w : Word) :
    decrement w = counter w.length (Controller.value w - 1) := by
  rw [decrement,SourceSpace.pred,GateInit.conv]

theorem decrement_length (w : Word) : (decrement w).length = w.length := by
  rw [decrement_eq,counter_length]

theorem decrement_value (w : Word) :
    Controller.value (decrement w) = Controller.value w - 1 := by
  rw [decrement_eq]
  exact counter_value (lt_of_le_of_lt (Nat.sub_le _ _) (counter_bound w))

theorem emptyCounter_field {n i : ℕ} (h : i < 2^n) :
    emptyCounter (counter n i) = decide (i = 0) := by
  rw [emptyCounter_eq,counter_value h]

theorem decrement_field {n i : ℕ} (h : i < 2^n) :
    decrement (counter n i) = counter n (i-1) := by
  rw [decrement_eq,counter_length,counter_value h]

theorem decrement_succ {n i : ℕ} (h : i+1 < 2^n) :
    decrement (counter n (i+1)) = counter n i := by
  rw [decrement_field h,Nat.add_sub_cancel]

#print axioms emptyCounter_poly
#print axioms decrement_poly
#print axioms emptyCounter_ok
#print axioms decrement_value
end Bridge.Workspace
