import SolverShellShiftConnect
import DividerSpineHinge

noncomputable section
namespace FreeNet.Distributed.DividerSpine
open SaddlePolygon SaddlePolygon.Boundary
set_option maxHeartbeats 350000

namespace Chain
variable (C : Chain) (s : Bool) (j : ℕ)
def nearEnd := C.anchor s j (C.lo j)
def farEnd := C.anchor s j (C.hi j)
def cutAt (v : ℝ) : Point :=
  if s then (C.crossAt (C.cut j v),v) else (v,C.crossAt (C.cut j v))
def entry := C.cutAt s j (mid j)
def outlet := C.cutAt s j (C.exit j)

theorem axis_near : coord s (C.nearEnd s j) = C.lo j := by cases s <;> rfl
theorem axis_far : coord s (C.farEnd s j) = C.hi j := by cases s <;> rfl
theorem axis_entry : coord s (C.entry s j) = mid j := by cases s <;> rfl
theorem axis_outlet : coord s (C.outlet s j) = C.exit j := by cases s <;> rfl

def OnJoin (p : Point) := C.join j (coord s p) = -C.T*coord (!s) p
def OnRim (p : Point) := -C.T*coord (!s) p = C.rim (coord s p)

theorem join_far : C.OnJoin s j (C.farEnd s j) := by
  unfold OnJoin
  rw [C.axis_far,C.join_old]
  cases s <;> exact (C.crossAt_mul _).symm

theorem join_near : C.OnJoin s j (C.nearEnd s (j+1)) := by
  unfold OnJoin
  rw [C.axis_near,C.join_new]
  cases s <;> exact (C.crossAt_mul _).symm

theorem join_entry : C.OnJoin s j (C.entry s j) := by
  unfold OnJoin
  rw [C.axis_entry,← C.cut_mid]
  cases s <;> exact (C.crossAt_mul _).symm

theorem rim_outlet (h : j < C.n) : C.OnRim s (C.outlet s j) := by
  unfold OnRim
  rw [C.axis_outlet,C.exit_eq h]
  cases s <;> exact C.crossAt_mul _

theorem rim_far : C.OnRim s (C.farEnd s C.n) := by
  unfold OnRim
  rw [C.axis_far,show C.hi C.n = C.last from rfl,C.rim_last]
  cases s <;> exact C.crossAt_mul _

def bridgeTip (s : Bool) : Point := if s then (8/10,9/10) else (9/10,8/10)

theorem rim_tip : C.OnRim s (bridgeTip s) := by
  unfold OnRim
  rw [show coord s (bridgeTip s) = 9/10 by cases s <;> rfl,C.rim_start,
    show coord (!s) (bridgeTip s) = 8/10 by cases s <;> rfl]
  ring

end Chain

variable {K : Set Point} {P : Outline K} {q : ℕ} {C : Chain} {s : Bool}
  {a b : Point} {j : ℕ}

def Tracks (_P : Outline K) (C : Chain) (s : Bool) : Prop :=
  ∀ z ∈ K, C.side (coord s z) (coord (!s) z)

namespace Tracks
variable (t : Tracks P C s) (A : Cuts C q)
include t A

theorem connector (ha : a ∈ P.verts) (hb : b ∈ P.verts)
    (h : j < C.n) (u : C.OnJoin s j a) (v : C.OnJoin s j b)
    (ab : coord s a < coord s b) : Trail.step P s a b := by
  let k : Fin C.n := ⟨j,h⟩
  apply Trail.ascend P ha hb ab (A.line 0 (.inl (.inr k))) C.T_pos
  · rw [A.join_val]; exact sub_eq_zero.mpr u
  · rw [A.join_val]; exact sub_eq_zero.mpr v
  intro z hz
  rw [A.join_val]
  exact sub_nonneg.mpr ((t z hz).1.2 _ h)

theorem rim (ha : a ∈ P.verts) (hb : b ∈ P.verts)
    (u : C.OnRim s a) (v : C.OnRim s b)
    (ab : coord s b < coord s a) : Trail.step P s a b := by
  apply Trail.descend P ha hb ab (A.line 0 (.inr (.inl ()))) (neg_neg_of_pos C.T_pos)
  · rw [A.rim_val]; exact sub_eq_zero.mpr u
  · rw [A.rim_val]; exact sub_eq_zero.mpr v
  intro z hz
  rw [A.rim_val]
  exact sub_nonneg.mpr (t z hz).2

#print axioms connector
#print axioms rim
end Tracks
end FreeNet.Distributed.DividerSpine
