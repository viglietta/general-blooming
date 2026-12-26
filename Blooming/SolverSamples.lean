import SolverUniform
import SolverFiber
import SolverFiberLimit
import SolverPerturb

namespace FiniteDrawing.FiniteZero
open Set
variable {ι : Type} [Fintype ι] {d D : ℕ} {F : (ι → ℝ) → ℝ}
    {f : ι → (ι → ℝ) → ℝ}

def rootLimits (D : ℕ) (f : ι → (ι → ℝ) → ℝ) :=
  {x : ι → ℝ | ((0 : ℝ),x) ∈ closure (roots D f)}

theorem rootLimits_bound (hf : ∀ i, Degree D (f i)) :
    (rootLimits D f).Finite ∧ (rootLimits D f).ncard ≤ (D+1)^Fintype.card ι := by
  apply limit_bound (R:=roots D f) (fun p hp => hp.1) (fun x _ hr => fiber_few hf x hr)
  intro ε he A _ x inj h
  exact uniform_bound hf he x inj (fun a => (h a).2)

def candidates (F : (ι → ℝ) → ℝ) (D : ℕ) (f : ι → (ι → ℝ) → ℝ) :=
  {z | F z = 0} ∩ rootLimits D f

theorem candidate_cover (h : Degree d F) (pos : ∀ z, 0 ≤ F z)
    (hf : ∀ i, Degree (2*d) (f i)) (inc : stationary d F ⊆ roots (2*d) f) :
    let T := candidates F (2*d) f
    T.Finite ∧ T.ncard ≤ (2*d+1)^Fintype.card ι ∧ T ⊆ {z | F z = 0} ∧
      ∀ x ∈ {z | F z = 0}, ∃ y ∈ T, JoinedIn {z | F z = 0} y x := by
  obtain ⟨fin,bd⟩ := rootLimits_bound hf
  refine ⟨fin.subset inter_subset_right,(ncard_le_ncard inter_subset_right fin).trans bd,
    inter_subset_left,?_⟩
  intro x hx
  obtain ⟨y,hy,lim⟩ := perturb h pos x hx
  exact ⟨y,⟨hy.target_mem,closure_mono inc lim⟩,hy.symm⟩

theorem improved_bound (h : Degree d F) :
    ∃ T : Set (ι → ℝ), T.Finite ∧ T.ncard ≤ (4*d+1)^Fintype.card ι ∧
      T ⊆ {z | F z = 0} ∧ ∀ x ∈ {z | F z = 0}, ∃ y ∈ T, JoinedIn {z | F z = 0} y x := by
  have h' := h.mul h
  obtain ⟨g,hg,e⟩ := uniform_critical h'
  have sub : stationary (d+d) (fun z => F z * F z) ⊆ roots (2*(d+d)) g :=
    fun p hp => ⟨hp.1,e p hp⟩
  have H := candidate_cover h' (fun z => mul_self_nonneg _) (fun i => (hg i).raise (by omega)) sub
  simp only [mul_eq_zero,or_self,show 2*(d+d) = 4*d by omega] at H
  exact ⟨_,H⟩

#print axioms rootLimits_bound
#print axioms candidate_cover
#print axioms improved_bound
end FiniteDrawing.FiniteZero
