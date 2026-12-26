import SolverWingEndFaces
import SolverWingScreen

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Pattern Comparisons.Wing
open Book.Attach Balance.Zigzag
open SaddleShell (Placement)
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {k : ℕ} {I : SingleCut.Instance k} {r H : ℝ}
  {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}

open FanSample (rowTurns colTurns rowChart colChart bound rowSlot colSlot)
open SaddleKin (leftD rightD leftH rightH intercept)
open SaddleMount.DividerPose (slope)
open Blade (Chain Isometric)

open Book Book.Machine
variable {ι U W : Type} [TopologicalSpace U] [Finite W]
variable {F : U → ι → Face} {M : ∀ x, Fans I (F x)}

namespace Fans

theorem continuous_cost (r : ℝ)
    (L : ∀ i, Blade.Moving fun x => ((M x).left i).pose)
    (R : ∀ j, Blade.Moving fun x => ((M x).right j).pose) (k : A I ⊕ B I) :
    Continuous fun x => (M x).cost r k := by
  cases k with
  | inl i => exact (L i).cost _ _
  | inr j => exact (R j).cost _ _

variable [PreconnectedSpace U]

theorem necessary (I : SingleCut.Instance k)
    (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))
    (b : BoardSize I r (bound I))
    (F : U → ι → Face) (safe : ∀ x, Safe (F x)) (M : ∀ x, Fans I (F x))
    (L : ∀ i, Blade.Moving fun x => ((M x).left i).pose)
    (R : ∀ j, Blade.Moving fun x => ((M x).right j).pose)
    (p : U → Data I) (hc : Continuous p)
    (α : U → Cut (Fintype.card (A I)) → ℝ)
    (β : U → Cut (Fintype.card (B I)) → ℝ) (z : U → ℝ)
    (ca : ∀ j, Continuous fun x => α x j) (cb : ∀ j, Continuous fun x => β x j)
    (c : U → ℝ) (br : Branch F z c)
    (q : W → U → ℝ) (cq : ∀ j, Continuous (q j))
    (strict : ∀ x, ClosedBox (p x) → box (α x) (β x) (z x) →
      (∀ j, 0 ≤ q j x) → ∀ j, 0 < q j x)
    (pull : ∀ x, ClosedBox (p x) → (∀ i, (M x).cost r i ≤ 10000) →
      box (α x) (β x) (z x) → 0 < c x → (∀ j, 0 < q j x) →
      ∃ w : Assembly I S T, (M x).Working w b (p x) ∧
        w.α = α x ∧ w.β = β x ∧ w.z = z x)
    {s t : U} (hs : ClosedBox (p s)) (bs : ∀ i, (M s).cost r i ≤ 10000)
    (qs : ∀ j, 0 ≤ q j s) (ws : box (α s) (β s) (z s))
    (cs : 0 ≤ c s) (ha : Completes (bits (p s)) (init I))
    (flat : z t = 0) : I.canReverse := by
  refine necessary_screened I (actual I S T) F safe p hc
    (fun j x => (M x).cost r j) (continuous_cost r L R) α β z ca cb c br q cq strict
    ?_ ?_ ?_ (s:=s) (t:=t) hs bs qs ws cs ha ?_
  · intro x a h u v d e
    obtain ⟨w,j,l,k,z'⟩ := pull x a h u v d
    rw [← l,← k,← z']
    exact j.supports e
  · intro x a h u v d i _
    obtain ⟨w,j,_⟩ := pull x a h u v d
    exact j.tail i
  · intro x a h u v d
    obtain ⟨w,j,_⟩ := pull x a h u v d
    exact j.logic
  intro bad
  exact bad.2.2.2.2.2.1.ne' flat

#print axioms necessary
end Fans
end TriangleTree.Crossing
