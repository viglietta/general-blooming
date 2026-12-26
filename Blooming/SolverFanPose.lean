import SolverFanRoot
import SolverSpineMetric

noncomputable section
namespace TriangleTree.Blade
open SaddleShell (Point sqDist)
open Book.Spine

structure Pose (m : ℕ) where
  apex : Point
  pivot : Point
  sample : Fin (m+1) → Point
  nonzero : ∀ i, 0 < Book.Spine.sq (sample i - apex)
  genuine : 0 < area (sample 0 - apex) (pivot - apex)

def slot (m i : ℕ) : Fin (m+1) :=
  ⟨min i m,Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem slot_start (m : ℕ) : slot m 0 = 0 := by
  apply Fin.ext
  simp [slot]

theorem slot_val {m i : ℕ} (p : i ≤ m) : (slot m i).val = i := min_eq_left p

theorem slot_end {m i : ℕ} (p : m ≤ i) : slot m i = Fin.last m :=
  Fin.ext (min_eq_right p)

namespace Pose
variable {m : ℕ} (P : Pose m)

def vector (i : ℕ) := P.sample (slot m i) - P.apex

def frame := root (P.nonzero 0) P.genuine

def rays : Rays where
  v i := P.frame.read (P.vector i)
  r i := Real.sqrt (Book.Spine.sq (P.vector i))
  positive i := Real.sqrt_pos.mpr (P.nonzero _)
  norm i := by rw [Frame.norm,Real.sq_sqrt (sq_ge _)]
  head := by rw [vector,slot_start]; exact read_head (P.nonzero 0) P.genuine

theorem radius (i : ℕ) :
    SaddleKin.sq (P.rays.v i) = sqDist (P.sample (slot m i)) P.apex := by
  exact (P.frame.norm (P.vector i)).trans (square _ _)

theorem chord (i : ℕ) :
    SaddleKin.sq (SaddleKin.sub (P.rays.v (i+1)) (P.rays.v i)) =
      sqDist (P.sample (slot m (i+1))) (P.sample (slot m i)) := by
  change SaddleKin.sq (SaddleKin.sub (P.frame.read (P.vector (i+1))) (P.frame.read (P.vector i))) = _
  rw [← Frame.difference,Frame.norm,vector,vector,sub_sub_sub_cancel_right,square]

theorem recover (i : ℕ) :
    P.frame.place (P.rays.v i) = P.sample (slot m i) - P.apex :=
  P.frame.recover _

theorem pivot_side : (P.frame.read (P.pivot-P.apex)).y < 0 :=
  pivot_sign (P.nonzero 0) P.genuine

end Pose
end TriangleTree.Blade
