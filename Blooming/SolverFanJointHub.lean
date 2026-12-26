import SolverFanJointFlat
import SolverFanJointExtract
import SolverFanJointPlane
import SolverWingCircle

noncomputable section
namespace TriangleTree.Blade.Joint
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing Book.Attach Book.Clear
open Book.Attach.Backbone
open SaddleShell (Placement)
open Crossing (Spun transport)
open SaddleKin (V coords point sub add sm)
open scoped Classical
set_option synthInstance.maxSize 512
set_option maxHeartbeats 440000

variable {r : ℝ} {a b : V}

theorem trim_line (h : Backbone r a b) (s : ℝ) :
    line (direction a b) a (s * span a b) = coords (trim a b s) := by
  have w : s * span a b * (1 / span a b) = s := by
    rw [mul_assoc,mul_one_div_cancel h.positive.ne',mul_one]
  have eq : sm (s * span a b) (direction a b) = sm s (sub b a) := by
    ext <;> simp only [sm,direction,← mul_assoc,w]
  rw [line,eq]
  ext <;> simp only [trim,point,SaddleShell.mix3,coords,add,sm,sub] <;> ring

variable {k : ℕ} (I : SingleCut.Instance k)
    (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))
    {s t : ℝ} {U : Type} [TopologicalSpace U] {E F : U → Placement} {z : Spin}

theorem center [PreconnectedSpace U] {y : U}
    (ce : ContinuousAtPoints E) (cf : ContinuousAtPoints F) (lt : s < t)
    (lo : ∀ x, (E x).f (coords (rim I S T s)) = (F x).f (coords (rim I S T s)))
    (hi : ∀ x, (E x).f (coords (rim I S T t)) = (F x).f (coords (rim I S T t)))
    (ok : Spin.valid (direction (footL I S) (footR I T)) z)
    (start : ∀ q : V, (F y).f (coords q) = (E y).f (coords
      (turnAt (direction (footL I S) (footR I T)) z (footL I S) q))) :
    ∃ C : Spun U (direction (footL I S) (footR I T)), C.spin y = z ∧
      ∀ x q, (F x).f (coords q) = (E x).f (coords (C.angle (footL I S) x q)) := by
  have h := binding I S T
  have ne := (mul_lt_mul_of_pos_right lt h.positive).ne
  have pos : 0 < SaddleKin.sq (direction (footL I S) (footR I T)) := by
    rw [h.unit]
    exact zero_lt_one
  obtain ⟨f,c,g,u⟩ := extract ce cf pos ne (o := footL I S)
    (by simp_rw [trim_line h]; exact lo) (by simp_rw [trim_line h]; exact hi) ok start
  exact ⟨⟨f,c,fun x => (u x).1⟩,g,fun x => (u x).2⟩

theorem at_half (lt : s < t) :
    ∃ w, (transport (opened (binding I S T) Real.pi) (coverL I S T s t)).apex =
      (coverR I S T s t).atPoint w := by
  have a : Front.depth r (footL I S) = 0 := vertex_on _ _ _ _
  have b : Front.depth r (footR I T) = 0 := vertex_on _ _ _ _
  have l : Front.depth r (topL I S) = 0 := vertex_on _ _ _ _
  have g : Front.depth r (topR I T) = 0 := vertex_on _ _ _ _
  have p := depth_move a b l Real.pi
  rw [Real.sin_pi,neg_zero,zero_mul,zero_mul] at p
  exact ⟨_,apex_eq (trim_plane a b s) (trim_plane a b t) g p
    (trim_side (same_side I S T).2 lt)⟩

#print axioms center
#print axioms at_half
end TriangleTree.Blade.Joint
