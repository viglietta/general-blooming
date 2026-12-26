import AcyclicStress

namespace TriangleTree.Comparisons
open SaddleMount.AcyclicStress
open scoped Classical
noncomputable section
variable {L R : Type} (C : L → R → Prop)

abbrev Pair := {e : L × R // C e.1 e.2}
def l (e : Pair C) := e.val.1
def r (e : Pair C) := e.val.2

structure Common : Prop where
  rows : ∀ i k, ∃ j, C i j ∧ C k j
  columns : ∀ j k, ∃ i, C i j ∧ C i k

theorem diameter (g : Common C) (x y : L ⊕ R) :
    ∃ n ≤ 3, Walk (l C) (r C) x y n := by
  cases x with
  | inl i =>
    cases y with
    | inl k =>
      obtain ⟨j,h,u⟩ := g.rows i k
      exact ⟨2,by decide,.backward (⟨(k,j),u⟩ : Pair C) (.forward (⟨(i,j),h⟩ : Pair C) (.stay _))⟩
    | inr k =>
      obtain ⟨a,_,t⟩ := g.columns k k
      obtain ⟨j,h,u⟩ := g.rows i a
      exact ⟨3,le_rfl,.forward (⟨(a,k),t⟩ : Pair C)
        (.backward (⟨(a,j),u⟩ : Pair C) (.forward (⟨(i,j),h⟩ : Pair C) (.stay _)))⟩
  | inr j =>
    cases y with
    | inr k =>
      obtain ⟨i,h,u⟩ := g.columns j k
      exact ⟨2,by decide,.forward (⟨(i,k),u⟩ : Pair C) (.backward (⟨(i,j),h⟩ : Pair C) (.stay _))⟩
    | inl k =>
      obtain ⟨b,_,t⟩ := g.rows k k
      obtain ⟨i,h,u⟩ := g.columns j b
      exact ⟨3,le_rfl,.backward (⟨(k,b),t⟩ : Pair C)
        (.forward (⟨(i,b),u⟩ : Pair C) (.backward (⟨(i,j),h⟩ : Pair C) (.stay _)))⟩

variable [Fintype L] [Fintype R] [Nonempty L]

omit [Fintype L] [Fintype R] in
theorem pair_exists (g : Common C) : Nonempty (Pair C) := by
  obtain ⟨i⟩ := ‹Nonempty L›
  obtain ⟨j,h,_⟩ := g.rows i i
  exact ⟨(i,j),h⟩

def uniform (g : Common C) : Guards (Pair C) L R where
  l := l C
  r := r C
  ρ := (Fintype.card (Pair C) : ℝ)⁻¹
  p _ := (Fintype.card (Pair C) : ℝ)⁻¹
  floor _ := le_rfl
  pos := by
    have := pair_exists C g
    exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  mass := by
    have := pair_exists C g
    have p : (0:ℝ) < Fintype.card (Pair C) := Nat.cast_pos.mpr Fintype.card_pos
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_inv_cancel₀ p.ne']
  d := 3
  length := by decide
  connected := diameter C g

#print axioms uniform
end
end TriangleTree.Comparisons
