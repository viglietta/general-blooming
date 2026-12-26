import SolverBookAffected

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open Balance.Zigzag Book.Attach
namespace Strip
variable {n : ℕ} {X : Type} [DecidableEq X] (e : X ≃ Fin n)

def depth (i : Fin n) := min (n-1) (min (2*i.val+1) (2*(n-i.val)))

theorem within (i : Fin n) : depth i ≤ n-1 := min_le_left _ _

theorem covers (x : X) (j : Cut n) :
    x ∈ pull e (whole j) ↔ j.val < depth (e x) := by
  rw [Balance.Zigzag.mem,whole,inside]
  unfold start stop depth
  omega

theorem incoming_prefix (x : X) :
    incoming e x = (List.finRange (n-1)).take (depth (e x)) := by
  let p (j : Cut n) := decide (x ∈ pull e (whole j))
  let m := depth (e x)
  have yes : ((List.finRange (n-1)).take m).filter p = (List.finRange (n-1)).take m := by
    apply List.filter_eq_self.mpr
    intro j hj
    obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp hj
    rw [List.getElem_take,List.getElem_finRange]
    apply decide_eq_true
    apply (covers e x _).mpr
    change i < m
    rw [List.length_take] at h
    exact (lt_min_iff.mp h).1
  have no : ((List.finRange (n-1)).drop m).filter p = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro j hj
    obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp hj
    rw [List.getElem_drop,List.getElem_finRange]
    intro h'
    have z := (covers e x _).mp (of_decide_eq_true h')
    exact Nat.not_lt_of_ge (Nat.le_add_right m i) z
  change (List.finRange (n-1)).filter p = _
  conv => lhs; rw [← List.take_append_drop m (List.finRange (n-1))]
  rw [List.filter_append,yes,no,List.append_nil]

theorem count (x : X) : (incoming e x).length = depth (e x) := by
  rw [incoming_prefix,List.length_take,List.length_finRange,min_eq_left (within _)]

#print axioms incoming_prefix
end Strip
end TriangleTree.Crossing
