import SolverTriangularAxisEnergy
import SolverTriangularAxisSystem
import SolverTriangularPinned

namespace Bridge.Workspace.Triangular.LocalAxis
open LeanCanny.ETR FiniteDrawing.FiniteZero Boundary Complexity
open Bridge.Emit (ones)
open SectionTerms (locus onVector)
noncomputable section

variable {X : Type} {s : X → Word} {k n : X → ℕ} {P h : X → Term}

theorem cover (hn : Space s (fun x => ones (n x))) (hk : Space s (fun x => ones (k x)))
    (hp : Space s (fun x => (P x).toData.toBits)) (hh : Space s (fun x => (h x).toData.toBits)) :
    ∃ M N, Short s M ∧ Short s N ∧ ∃ q : ∀ x, Fin (n x) → Polar.Table,
      Param.AxisAccess s q ∧ ∀ x (z : Fin (k x) → ℝ),
      (∀ i, Live (M x) (N x) (axis (M x) (N x) (q x i) z)) ∧
      ∀ v, let K := Sweep.fiber (BoxCut.domain (n x) (P x) z) (onVector (n x) (h x)) v
           ∀ u ∈ K, ∃ y ∈ pathComponentIn K u,
             ∀ i, Extremum.twoValue (N x) (M x) (axis (M x) (N x) (q x i) z) v (y i) = 0 := by
  let d := fun x => bound (n x) (k x) (P x) (h x)
  have hf := term_space hn hk hp hh
  have hd : Space s (fun x => ones (d x)) := by
    apply (hf.unaryLength.unaryAdd (Space.unaryConst s 2)).change
    intro x
    rw [LeanCanny.Data.length_toBits]
    rfl
  obtain ⟨M,N,hM,hN,q,hq,spec⟩ := axes hk hn hd hf (by intro x; unfold d bound; omega)
    (F:=fun x => energy (n x) (k x) (P x) (h x)) (fun x => term_eval _ _ _ _)
  refine ⟨M,N,hM,hN,q,hq,fun x z => ⟨(spec x z).1,?_⟩⟩
  intro v
  dsimp only
  rw [← energy_zero]
  intro u hu
  obtain ⟨y,hy,lim⟩ := perturb (energy_degree (n x) (k x) (P x) (h x) (params z v))
    (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) u hu
  exact ⟨y,hy,(spec x z).2 v y lim⟩

theorem coordinate_cover (hn : Space s (fun x => ones (n x)))
    (hp : Space s (fun x => (P x).toData.toBits)) (le : ∀ x, k x < n x)
    (hk : Space s (fun x => ones (k x))) :
    ∃ M N, Short s M ∧ Short s N ∧ ∃ q : ∀ x, Fin (n x) → Polar.Table,
      Param.AxisAccess s q ∧ ∀ x (z : Fin (k x) → ℝ),
      (∀ i, Live (M x) (N x) (axis (M x) (N x) (q x i) z)) ∧
      ∀ v, let K := Sweep.fiber (BoxCut.face (locus (n x) (P x)) (le x).le z)
             (fun w => w ⟨k x,le x⟩) v
           ∀ u ∈ K, ∃ y ∈ pathComponentIn K u,
             ∀ i, Extremum.twoValue (N x) (M x) (axis (M x) (N x) (q x i) z) v (y i) = 0 := by
  obtain ⟨M,N,hM,hN,q,hq,spec⟩ :=
    cover hn hk (BoxCut.pinned_space hn hp hk) hk.variableTerm
  refine ⟨M,N,hM,hN,q,hq,fun x z => ?_⟩
  have h := spec x z
  rw [BoxCut.pinned_domain (P x) (le x).le z,
    BoxCut.coordinate (⟨k x,le x⟩ : Fin (n x))] at h
  exact h

#print axioms cover
#print axioms coordinate_cover
end
end Bridge.Workspace.Triangular.LocalAxis
