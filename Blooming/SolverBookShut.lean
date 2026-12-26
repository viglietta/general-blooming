import SolverBookHub
import SolverWingCarry
import SolverBookSpine

noncomputable section
namespace TriangleTree.Book.Attach
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress Finset
open scoped Classical
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 512

open SaddleKin (V)
open SaddleMount.DividerPose (Pivot)
open Comparisons Comparisons.Wing

variable {k : ℕ} (I : SingleCut.Instance k) {r σ c : ℝ}
    (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))
    {ι : Type} {P : ι → Face} {i j : ι} {s t : ℝ}

def rim (u : ℝ) := trim (footL I S) (footR I T) u

def coverL (s t : ℝ) := hub (rim I S T s) (rim I S T t) (topL I S)
def coverR (s t : ℝ) := hub (rim I S T s) (rim I S T t) (topR I T)

theorem shut_at_hub (ne : i ≠ j) (lt : s < t)
    (f : P i = coverL I S T s t) (g : P j = coverR I S T s t) : Shut P := by
  have a : SaddleKin.Q (1/r^3) (r^10) (footL I S) = 0 := vertex_on _ _ _ _
  have b : SaddleKin.Q (1/r^3) (r^10) (footR I T) = 0 := vertex_on _ _ _ _
  obtain ⟨l,u⟩ := same_side I S T
  exact hub_shut ne f g (trim_plane a b s) (trim_plane a b t)
    (vertex_on _ _ _ _) (vertex_on _ _ _ _) (trim_side l lt) (trim_side u lt)

theorem Opening.closed {a b : V} (v : Opening a b σ 0 c) (p : V) :
    (spine a b σ 0 c).move p = p := by
  have h := v.circle
  simp only [mul_zero,zero_div,zero_pow (by decide : 2 ≠ 0),zero_add] at h
  have eq : c = 1 := by nlinarith only [h,v.cosine,sq_nonneg (c-1)]
  ext <;> simp [Pivot.move,spine,eq,SaddleKin.add,SaddleKin.sub,SaddleKin.sm,SaddleKin.transform]

#print axioms shut_at_hub
#print axioms Opening.closed
end TriangleTree.Book.Attach
end

noncomputable section
namespace TriangleTree.Book.Attach
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress Finset
open scoped Classical
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 512

open Comparisons Comparisons.Wing
open Crossing (transport)
open SaddleKin (point coords)

variable {k : ℕ} (I : SingleCut.Instance k) {r σ c : ℝ}
    (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))
    {ι : Type} {P : ι → Face} {i j : ι} {s t : ℝ}

theorem folded_hub (v : Opening (footL I S) (footR I T) σ 0 c) (F : Face) :
    transport (v.regular (binding I S T)).place F = F := by
  have e (p : SaddleShell.Point) : (v.regular (binding I S T)).place.f p = p :=
    congrArg coords (v.closed (point p))
  rw [transport,e,e,e]

theorem closed_hit (v : Opening (footL I S) (footR I T) σ 0 c)
    (ne : i ≠ j) (lt : s < t)
    (f : P i = transport (v.regular (binding I S T)).place (coverL I S T s t))
    (g : P j = coverR I S T s t) : ¬ Safe P :=
  shut_hit (shut_at_hub I S T ne lt (f.trans (folded_hub I S T v _)) g)

#print axioms closed_hit
end TriangleTree.Book.Attach
