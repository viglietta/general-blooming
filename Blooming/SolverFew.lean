import SolverCover
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace FiniteDrawing.Signs
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def Few (s : Set X) : Prop :=
  ∃ t : Set X, t.Finite ∧ t ⊆ s ∧ ∀ a ∈ s, ∃ x ∈ t, JoinedIn s x a

theorem Few.image {s : Set X} {f : X → Y} (h : Few s) (hf : ContinuousOn f s) :
    Few (f '' s) := by
  obtain ⟨t,fin,sub,rep⟩ := h
  refine ⟨f '' t,fin.image f,Set.image_mono sub,?_⟩
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨x,hx,p⟩ := rep a ha
  exact ⟨f x,Set.mem_image_of_mem f hx,p.map hf⟩

variable (F G : X → ℝ)
omit [TopologicalSpace X] in
theorem project_inequality :
    Prod.fst '' {z : X × ℝ | (F z.1)^2 + (G z.1 - z.2^2)^2 = 0} =
      {x | F x = 0 ∧ 0 ≤ G x} := by
  ext x
  constructor
  · rintro ⟨⟨y,t⟩,h,rfl⟩
    change (F y)^2 + (G y - t^2)^2 = 0 at h
    rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),sq_eq_zero_iff,
      sq_eq_zero_iff,sub_eq_zero] at h
    exact ⟨h.1,h.2.symm ▸ sq_nonneg t⟩
  · rintro ⟨hx,hg⟩
    refine ⟨(x,Real.sqrt (G x)),?_,rfl⟩
    simp [hx,Real.sq_sqrt hg]

theorem few_inequality (h : Few {z : X × ℝ | (F z.1)^2 + (G z.1 - z.2^2)^2 = 0}) :
    Few {x | F x = 0 ∧ 0 ≤ G x} := by
  rw [← project_inequality F G]
  exact h.image continuous_fst.continuousOn

variable {ι : Type} [Fintype ι]
omit [TopologicalSpace X] in
theorem project_inequalities (g : ι → X → ℝ) :
    Prod.fst '' {z : X × (ι → ℝ) | (F z.1)^2 + ∑ i, (g i z.1 - (z.2 i)^2)^2 = 0} =
      {x | F x = 0 ∧ ∀ i, 0 ≤ g i x} := by
  ext x
  constructor
  · rintro ⟨⟨y,t⟩,h,rfl⟩
    change (F y)^2 + ∑ i, (g i y - (t i)^2)^2 = 0 at h
    rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      sq_eq_zero_iff,Finset.sum_sq_eq_zero_iff] at h
    refine ⟨h.1,fun i => ?_⟩
    have e := sub_eq_zero.mp (h.2 i (Finset.mem_univ _))
    exact e.symm ▸ sq_nonneg (t i)
  · rintro ⟨hx,hg⟩
    refine ⟨(x,fun i => Real.sqrt (g i x)),?_,rfl⟩
    simp [hx,fun i => Real.sq_sqrt (hg i)]

theorem few_inequalities (g : ι → X → ℝ)
    (h : Few {z : X × (ι → ℝ) | (F z.1)^2 + ∑ i, (g i z.1 - (z.2 i)^2)^2 = 0}) :
    Few {x | F x = 0 ∧ ∀ i, 0 ≤ g i x} := by
  rw [← project_inequalities F g]
  exact h.image continuous_fst.continuousOn

theorem few_system {κ : Type} [Fintype κ] (f : κ → X → ℝ) (g : ι → X → ℝ)
    (h : Few {z : X × (ι → ℝ) | (∑ j, (f j z.1)^2) + ∑ i, (g i z.1 - (z.2 i)^2)^2 = 0}) :
    Few {x | (∀ j, f j x = 0) ∧ ∀ i, 0 ≤ g i x} := by
  have equal :
      Prod.fst '' {z : X × (ι → ℝ) | (∑ j, (f j z.1)^2) + ∑ i, (g i z.1 - (z.2 i)^2)^2 = 0} =
        {x | (∀ j, f j x = 0) ∧ ∀ i, 0 ≤ g i x} := by
    ext x
    constructor
    · rintro ⟨⟨y,t⟩,q,rfl⟩
      change (∑ j, (f j y)^2) + ∑ i, (g i y - (t i)^2)^2 = 0 at q
      rw [add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _),Finset.sum_sq_eq_zero_iff,
        Finset.sum_sq_eq_zero_iff] at q
      refine ⟨fun j => q.1 j (Finset.mem_univ _),fun i => ?_⟩
      have e := sub_eq_zero.mp (q.2 i (Finset.mem_univ _))
      exact e.symm ▸ sq_nonneg (t i)
    · rintro ⟨hx,hg⟩
      refine ⟨(x,fun i => Real.sqrt (g i x)),?_,rfl⟩
      simp [hx,fun i => Real.sq_sqrt (hg i)]
  rw [← equal]
  exact h.image continuous_fst.continuousOn

#print axioms few_system
#print axioms Few.image
#print axioms few_inequality
#print axioms few_inequalities
end FiniteDrawing.Signs
