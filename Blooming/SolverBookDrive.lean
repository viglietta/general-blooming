import SolverBookPivot

noncomputable section
namespace TriangleTree.Book.Attach
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress Finset
open scoped Classical
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 512

open SaddleMount SaddleMount.DividerPose SaddleKin SupportGuard
open Pair (abs_prod)
variable {r a t s c i j m σ : ℝ}

def drive (d : Side) (r a t s c : ℝ) : Pivot := match d with
  | .left => Lever.pivotL r a t s c
  | .right => Lever.pivotR r a t s c

theorem drive_circle (d : Side) (r a t s c : ℝ) :
    (drive d r a t s c).sn = s ∧ (drive d r a t s c).cs = c := by
  cases d <;> exact ⟨rfl,rfl⟩

theorem drive_norm (d : Side) (r a t s c : ℝ) : SaddleKin.sq (drive d r a t s c).d = 1 := by
  cases d
  · exact (Lever.unit r a t s c).1
  exact (Lever.unit r a t s c).2

theorem drive_arm (d : Side) (r a t s c i j : ℝ) :
    (drive d r a t s c).arm i j =
      d.base (Lever.moment r a t (d.X ⟨i,j,0⟩) (d.Y ⟨i,j,0⟩)) := by
  cases d
  · exact Lever.armL _ _ _ _ _ _ _
  exact Lever.armR _ _ _ _ _ _ _

theorem Chord.valid (h : Chord r a t) (d : Side) (hi : |i| ≤ 1/r) (hj : |j| ≤ 1/r)
    (circle : s^2+c^2=1) (cos : 0 ≤ c) (sin : |s| ≤ 2*σ) :
    DividerPose.Valid r i j (8/r) (2*σ) (drive d r a t s c) := by
  have pr := h.pos
  have u : |(0:ℝ)| ≤ 2/r^3 := by rw [abs_zero]; positivity
  have b := Lever.box (drive_norm d r a t s c)
  cases d
  · refine ⟨b,h.origin.1,u,h.origin.2.1,?_,circle,cos,sin⟩
    change |(Lever.pivotL r a t s c).arm i j| ≤ 8/r-2
    rw [Lever.armL]
    exact h.cap_arm hi hj
  refine ⟨b,u,h.origin.1,h.origin.2.2,?_,circle,cos,sin⟩
  change |(Lever.pivotR r a t s c).arm i j| ≤ 8/r-2
  rw [Lever.armR,abs_neg]
  exact h.cap_arm hj hi

theorem Chord.model_arm (h : Chord r a t) (d : Side) (s c : ℝ)
    (hi : |i| ≤ 1/r) (hj : |j| ≤ 1/r) (u : |m-d.X ⟨i,j,0⟩| ≤ 6*r^16) :
    |(drive d r a t s c).arm i j - d.base (t-m)| ≤ r^15 := by
  rw [drive_arm]
  have v := h.accurate hi hj
  have w := h.accurate hj hi
  cases d <;> simp only [Side.base,Side.X,Side.Y] at u ⊢ <;>
    rw [abs_le] <;> constructor <;>
    linarith only [abs_le.mp v,abs_le.mp w,abs_le.mp u,h.drop 19 15,h.drop 16 15,
      pow_pos h.pos 15]

#print axioms Chord.valid
#print axioms Chord.model_arm
end TriangleTree.Book.Attach
