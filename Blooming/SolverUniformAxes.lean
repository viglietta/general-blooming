import SolverPolyInputs
import SolverCompanionGuard
import SolverTensorLift
import SolverDrawingEquation

namespace Bridge.Workspace.Polar
open Complexity LeanCanny.ETR
open FiniteDrawing.FiniteZero FiniteDrawing.FiniteZero.Reciprocal
open Thom
open Emit (ones)
noncomputable section

variable {X : Type} {s : X → Word} {n : X → ℕ} {f : X → Formula}

def request (s : X → Word) (n : X → ℕ) (a : (x : X) × Fin (n x)) :=
  pairWords (s a.1) (ones a.2.val)

theorem coordinates (hn : Space s (fun x => ones (n x)))
    (hf : Space s (fun x => (f x).toData.toBits)) :
    ∃ P : ∀ x, Fin (n x) → Poly, Companion.Family s P ∧
      (∀ x i, natDegree (P x i) ≤ orderBound (n x) (f x)) ∧
      (∀ x i, P x i ≠ 0) ∧
      ∀ x z, z ∈ sampleSet (n x) (f x) → ∀ i, (P x i).eval (z (.inl i)) = 0 := by
  let J := (x : X) × Fin (n x)
  have h : Space (request s n) (fun a => pairWords (s a.1) (ones a.2.val)) := Space.id _
  have dim := hn.lift Sigma.fst h.fstField
  have formula := hf.lift Sigma.fst h.fstField
  let D (a : J) := orderBound (n a.1) (f a.1)
  have d : Short (request s n) D := order_space dim formula
  obtain ⟨g,hg,e⟩ := formula_equation dim formula (fun a => Sum.inl a.2)
    (Short.ofUnary h.sndField)
  let P (x : X) (i : Fin (n x)) := fromCoeffs (D ⟨x,i⟩) (g ⟨x,i⟩)
  have hp := PolyAccess.ofCoeffs d hg
  refine ⟨P,Companion.Family.ofFin (Short.ofUnary hn) ?_,fun _ _ => fromCoeffs_degree _ _,?_,?_⟩
  · intro Y u x i ctx hi
    have a := Space.onesOfShort hi (hn.lift x ctx) (fun y => (i y).isLt.le)
    exact hp.lift (fun y => ⟨x y,i y⟩) (ctx.pair a)
  · intro x i
    obtain ⟨j,ne⟩ := (e ⟨x,i⟩).1
    exact fromCoeffs_ne ⟨j.val,Nat.le_of_lt_succ j.isLt,ne⟩
  · intro x z hz i
    unfold P
    rw [fromCoeffs_value,Thom.value,← Fin.sum_univ_eq_sum_range]
    exact (e ⟨x,i⟩).2 z hz

#print axioms coordinates
end
end Bridge.Workspace.Polar
