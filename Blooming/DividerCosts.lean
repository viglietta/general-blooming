import DividerPenalty
import DividerModel
noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleMount SaddleMount.GuardChord SaddlePolygon
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r : ℝ}

namespace Board
variable {Z : Scheme I} (B : Board Z r) (l : Row I) (k : Col I)

theorem activeL : k ∈ (B.leftStrip l).active ↔ (B.model l k).tested = true := by
  change k ∈ Z.P.totalL l ↔ ((entry I l k).isSome || decide (Z.P.guard l k)) = true
  simp [GuardSlots.Plan.totalL,used,entry]
theorem activeR : l ∈ (B.rightStrip k).active ↔ (B.model l k).tested = true := by
  change l ∈ Z.P.totalR k ↔ ((entry I l k).isSome || decide (Z.P.guard l k)) = true
  simp [GuardSlots.Plan.totalR,GuardSlots.rightUsed,entry]

theorem costL (x : ℝ) :
    (B.leftStrip l).cost k x = (B.model l k).penalty (B.model l k).B (x-(B.model l k).j) := by
  unfold Strip.cost Pair.penalty
  simp only [B.activeL]
  have e : (B.model l k).g = r^44 := by change r^20*r^24 = _; ring
  rw [e]; rfl

theorem costR (x : ℝ) :
    (B.rightStrip k).cost l x = (B.model l k).penalty (B.model l k).A (x-(B.model l k).i) := by
  unfold Strip.cost Pair.penalty
  simp only [B.activeR]
  have e : (B.model l k).g = r^44 := by change r^20*r^24 = _; ring
  rw [e]; rfl

theorem tanL (x : ℝ) :
    (B.leftStrip l).tangentAt k x = (B.model l k).h + (B.model l k).l*(x-(B.model l k).j) :=
  rfl

theorem tanR (x : ℝ) :
    (B.rightStrip k).tangentAt l x = - (B.model l k).h + (B.model l k).k*(x-(B.model l k).i) := by
  change r^20*((B.row l).i^2-(B.col k).i^2) + (B.model l k).k*(x-(B.model l k).i) =
       -(r^20*((B.col k).i^2-(B.row l).i^2)) + _
  ring

theorem lower {x : Point} (a : (B.leftStrip l).admissible x) :
    (B.model l k).lower x.1 ≤ x.2 := by
  have h := ((B.leftStrip l).strong k a).1
  rw [B.costL,B.tanL,show (B.leftStrip l).s = 1 from B.left l,one_mul] at h
  unfold Pair.lower
  linarith only [h]

theorem upper {x : Point} (a : (B.rightStrip k).admissible x) :
    x.2 ≤ (B.model l k).upper x.1 := by
  have h := ((B.rightStrip k).strong l a).1
  rw [B.costR,B.tanR,show (B.rightStrip k).s = -1 from B.right k,neg_one_mul] at h
  unfold Pair.upper
  linarith only [h]

theorem guarded (hg : Z.P.guard l k) (wall : r^45 ≤ B.wall l k)
    {y z u w : ℝ}
    (a : (y,z) ∈ convexHull ℝ (B.generators (.inl l)))
    (b : (u,w) ∈ convexHull ℝ (B.generators (.inr k)))
    (e : (B.model l k).Extents r y z u w) :
    (B.model l k).GuardExtents r y z u w := by
  have t : (B.model l k).tested = true := by simp [model,Pair.mount,hg]
  have lo := (B.leftStrip l).onHull k ((B.activeL l k).mpr t) (B.bladeL l).toCut (y,z) a
  have hi := (B.rightStrip k).onHull l ((B.activeR l k).mpr t) (B.bladeR k).toCut (u,w) b
  have e1 : (B.leftStrip l).shift k = B.wall l k/40 := by
    change B.shift l k = _
    simp [shift,hg]
  have e2 : (B.rightStrip k).shift l = B.wall l k/40 := e1
  rw [B.tanL,e1,show (B.leftStrip l).s = 1 from B.left l,one_mul] at lo
  rw [B.tanR,e2,show (B.rightStrip k).s = -1 from B.right k,neg_one_mul] at hi
  apply e.with_guard
  · dsimp only at lo; linarith only [lo,wall]
  · dsimp only at hi; linarith only [hi,wall]

end Board
end FreeNet.Distributed.Twelve
