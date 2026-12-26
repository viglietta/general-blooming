import SolverAxisSample

namespace Bridge.Workspace.Param
open LeanCanny.ETR FiniteDrawing.FiniteZero Boundary Complexity
open Emit (ones)
noncomputable section

open SectionTerms (locus onVector)
open Sweep (fiber)
variable {X : Type} {s : X → Word} {n : X → ℕ} {P h : X → Term}

theorem cover (hn : Space s (fun x => ones (n x)))
    (hp : Space s (fun x => (P x).toData.toBits)) (hh : Space s (fun x => (h x).toData.toBits)) :
    ∃ M N, Short s M ∧ Short s N ∧ ∃ g : ∀ x, Fin (n x) → Polar.Table, AxisAccess s g ∧
      (∀ x i, BivarNZ (M x) (N x) (g x i)) ∧
      ∀ x v, let K := fiber (locus (n x) (P x)) (onVector (n x) (h x)) v
             ∀ z ∈ K, ∃ y ∈ pathComponentIn K z,
               ∀ i, Bivariate (M x) (N x) (g x i) v (y i) = 0 := by
  let d := fun x => budget (n x) (P x) (h x)
  have hf := slice_space hn hp hh
  have hd : Space s (fun x => ones (d x)) := by
    apply (hf.unaryLength.unaryAdd (Space.unaryConst s 2)).change
    intro x
    rw [LeanCanny.Data.length_toBits]
    rfl
  obtain ⟨hm,hn',g,hg,ne,e⟩ := axes hn hd hf (by intro x; unfold d budget; omega)
    (F:=fun x => sliceCost (n x) (P x) (h x)) (fun x => slice_eval _ _ _)
  refine ⟨_,_,hm,hn',g,hg,ne,?_⟩
  intro x v
  dsimp only
  rw [← slice_zero]
  intro z hz
  obtain ⟨y,hy,lim⟩ := perturb (slice_degree (n x) (P x) (h x) v)
    (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) z hz
  exact ⟨y,hy,e x v y lim⟩

#print axioms cover

end
end Bridge.Workspace.Param
