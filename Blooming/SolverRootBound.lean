import SolverRootMonomial

namespace FiniteDrawing.FiniteZero
namespace RootBox
variable {ι A : Type} (x : A → ι → ℝ) (inj : Function.Injective x)
include inj

theorem separate {a b : A} (ne : a ≠ b) :
    ∃ g, PolynomialFn g ∧ g (x a) = 1 ∧ g (x b) = 0 := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp (inj.ne ne)
  let c := (x a i - x b i)⁻¹
  refine ⟨fun z => (z i + -x b i) * c,
    ⟨1+0, .mul (.add (.coord i) ((Degree.const _).raise (by decide))) (.const c)⟩,?_,?_⟩
  · change (x a i + -x b i) * c = 1
    rw [← sub_eq_add_neg]
    exact mul_inv_cancel₀ (sub_ne_zero.mpr h)
  · simp

theorem interpolate (a : A) (t : Finset A) :
    ∃ g, PolynomialFn g ∧ g (x a) = 1 ∧ ∀ b ∈ t, a ≠ b → g (x b) = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨_,⟨0,.const 1⟩,rfl,by simp⟩
  | @insert b t _ ih =>
    obtain ⟨g,⟨n,dg⟩,u,v⟩ := ih
    by_cases e : a = b
    · refine ⟨g,⟨n,dg⟩,u,fun z hz ne => v z ?_ ne⟩
      rcases Finset.mem_insert.mp hz with rfl|h
      · exact (ne e).elim
      · exact h
    obtain ⟨r,⟨m,dr⟩,ra,rb⟩ := separate x inj e
    refine ⟨_,⟨m+n,dr.mul dg⟩,by simp [u,ra],?_⟩
    intro z hz ne
    rcases Finset.mem_insert.mp hz with rfl|h
    · simp [rb]
    · simp [v z h ne]

theorem full [Fintype A] (S : Submodule ℝ (A → ℝ))
    (h : ∀ g, PolynomialFn g → (fun a => g (x a)) ∈ S) : S = ⊤ := by
  classical
  let delta (a b : A) : ℝ := if a = b then 1 else 0
  have hd (a : A) : delta a ∈ S := by
    obtain ⟨g,hg,u,v⟩ := interpolate x inj a Finset.univ
    have q : delta a = fun z => g (x z) := by
      funext b
      by_cases ne : a = b
      · subst b
        simp [delta,u]
      · simp [delta,ne,v b (Finset.mem_univ _) ne]
    rw [q]
    exact h g hg
  apply Submodule.eq_top_iff'.mpr
  intro y
  have e : y = ∑ a, y a • delta a := by
    funext b
    simp [Finset.sum_apply,delta]
  rw [e]
  exact S.sum_mem fun a _ => S.smul_mem _ (hd a)

end RootBox

theorem root_bound {ι : Type} [Fintype ι] (D : ℕ)
    (f : ι → (ι → ℝ) → ℝ) (hf : ∀ i, Degree D (f i))
    {A : Type} [Fintype A] (x : A → ι → ℝ) (inj : Function.Injective x)
    (he : ∀ a i, x a i ^ (D+1) = f i (x a)) :
    Fintype.card A ≤ (D+1)^Fintype.card ι := by
  classical
  have h := RootBox.full x inj (RootBox.box D x)
    (fun _ hg => RootBox.polynomial_mem D f hf x he hg)
  unfold RootBox.box at h
  simpa only [Module.finrank_pi,Fintype.card_fun,Fintype.card_fin] using
    finrank_le_of_span_eq_top h

theorem roots_finite {ι : Type} [Fintype ι] (D : ℕ)
    (f : ι → (ι → ℝ) → ℝ) (hf : ∀ i, Degree D (f i)) :
    {x : ι → ℝ | ∀ i, x i ^ (D+1) = f i x}.Finite := by
  by_contra h
  let N := (D+1)^Fintype.card ι
  let g := Set.Infinite.natEmbedding _ h
  have b := root_bound D f hf (fun a : Fin (N+1) => (g a.val).val)
    (fun _ _ e => Fin.ext (g.injective (Subtype.ext e))) (fun a => (g a.val).property)
  rw [Fintype.card_fin] at b
  exact Nat.not_succ_le_self N b

#print axioms roots_finite
#print axioms root_bound
end FiniteDrawing.FiniteZero
