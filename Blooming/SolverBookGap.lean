import SolverBookResidual
import SolverBookHeightCap

noncomputable section
namespace TriangleTree.Book.Attach
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress Finset
open scoped Classical
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 512

open SaddleKin (V coords point)
open Comparisons Comparisons.Wing Balance.Zigzag

variable {k : ℕ} (I : SingleCut.Instance k) {r σ : ℝ}
    (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))
    {α c : Cut (Fintype.card (A I)) → ℝ}
    {β d : Cut (Fintype.card (B I)) → ℝ} {p q : V}
    (x : A I) (y : B I)
    {z g : ℝ}

theorem gap_residual (a : 0 ≤ σ) (b : 2*σ ≤ r^44) (l : Angles σ α c)
    (u : Angles σ β d) (s : Opening (footL I S) (footR I T) σ z g)
    (t : Pattern.Edge (links I)) :
    let i := (plan I).l t
    let j := (plan I).r t
    Initial r (abscissa I i) (ordinate I j) p →
    Initial r (abscissa I i) (ordinate I j) q →
    |((placeL I S T l s i).f (coords p)).2.2 - ((placeR I T u j).f (coords q)).2.2 -
      (p.z-q.z) - σ*(actual I S T).gap α β z t| ≤ 4*σ*r^12 := by
  intro i j h k
  have m := (displacementL I S T i j a b l s h).linear
  have n := (displacementR I S T i j a b u k).linear
  rw [height_gap,abs_le]
  simp only [point,i,j] at m n ⊢
  constructor <;> linarith only [abs_le.mp m,abs_le.mp n]

#print axioms gap_residual
end TriangleTree.Book.Attach
