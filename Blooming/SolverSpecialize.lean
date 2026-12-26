import SolverGradient

namespace FiniteDrawing.FiniteZero
open Finset

theorem specialize_row {ι : Type} {R : Set (ℝ × (ι → ℝ))}
    (pos : ∀ p ∈ R, 0 < p.1) (i : ι) {M N : ℕ}
    (c : Fin (M+1) → Fin (N+1) → ℝ) (ne : ∃ a b, c a b ≠ 0)
    (rel : ∀ p ∈ R, (∑ a, ∑ b, c a b * ((p.1⁻¹)^a.val * (p.2 i)^b.val)) = 0) :
    ∃ A, (∃ b, c A b ≠ 0) ∧ ∀ x, ((0:ℝ),x) ∈ closure R →
      (∑ b, c A b * (x i)^b.val) = 0 := by
  classical
  let rows := univ.filter (fun a => ∃ b, c a b ≠ 0)
  have mem (a) : a ∈ rows ↔ ∃ b, c a b ≠ 0 := by simp only [rows,mem_filter,mem_univ,true_and]
  obtain ⟨k,hk⟩ := ne
  obtain ⟨A,hA,top⟩ := exists_max_image rows Fin.val ⟨k,(mem k).mpr hk⟩
  refine ⟨A,(mem A).mp hA,?_⟩
  have above {a : Fin (M+1)} (h : A.val < a.val) (b) : c a b = 0 := by
    by_contra e
    exact h.not_ge (top a ((mem a).mpr ⟨b,e⟩))
  let Q (p : ℝ × (ι → ℝ)) :=
    ∑ a, ∑ b, c a b * (p.1^(A.val-a.val) * (p.2 i)^b.val)
  have cont : Continuous Q :=
    continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      continuous_const.mul ((continuous_fst.pow _).mul
        (((continuous_apply i).comp continuous_snd).pow _))
  have sub : R ⊆ {p | Q p = 0} := by
    intro p hp
    change Q p = 0
    calc
      Q p = p.1^A.val * (∑ a, ∑ b, c a b * ((p.1⁻¹)^a.val * (p.2 i)^b.val)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        rcases le_or_gt a.val A.val with le|gt
        · rw [pow_sub₀ p.1 (pos p hp).ne' le,inv_pow]
          ring
        · simp [above gt b]
      _ = 0 := by rw [rel p hp,mul_zero]
  intro x hx
  have eq : Q (0,x) = 0 := closure_minimal sub (isClosed_eq cont continuous_const) hx
  unfold Q at eq
  rw [Finset.sum_eq_single A] at eq
  · simpa using eq
  · intro a _ neq
    apply Finset.sum_eq_zero
    intro b _
    rcases lt_or_gt_of_ne (show a.val ≠ A.val from fun e => neq (Fin.ext e)) with lt|gt
    · simp [zero_pow (Nat.sub_pos_of_lt lt).ne']
    · simp [above gt b]
  · simp

theorem specialize {ι : Type} {R : Set (ℝ × (ι → ℝ))}
    (pos : ∀ p ∈ R, 0 < p.1) (i : ι) {M N : ℕ}
    (c : Fin (M+1) → Fin (N+1) → ℚ) (ne : ∃ a b, c a b ≠ 0)
    (rel : ∀ p ∈ R, (∑ a, ∑ b, (c a b : ℝ) * ((p.1⁻¹)^a.val * (p.2 i)^b.val)) = 0) :
    ∃ g : Fin (N+1) → ℚ, (∃ b, g b ≠ 0) ∧ ∀ x, ((0:ℝ),x) ∈ closure R →
      (∑ b, (g b : ℝ) * (x i)^b.val) = 0 := by
  obtain ⟨A,⟨b,nb⟩,eq⟩ := specialize_row pos i (fun a b => (c a b : ℝ)) (by simpa using ne) rel
  exact ⟨c A,⟨b,by simpa using nb⟩,eq⟩

#print axioms specialize_row
#print axioms specialize
end FiniteDrawing.FiniteZero
