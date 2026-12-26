import SparseIncidenceBounds

namespace FreeNet.Network
noncomputable section
open Set
variable {E V : Type} (G : Network E V)

theorem rowsAt_pair [Finite V] (j₀ : V)
    (h : ∀ i, Nat.card {j // ((G.gate j).band i).isSome = true} ≤ 2)
    (l : L E) (hv : l ≠ .v) (hw : l ≠ .w) : Nat.card (G.rowsAt j₀ l) ≤ 5 := by
  classical
  cases l with
  | v => exact (hv rfl).elim
  | w => exact (hw rfl).elim
  | x i =>
    let T := {j | ((G.gate j).band i).isSome = true}
    have ht : T.ncard ≤ 2 := by rw [← Nat.card_coe_set_eq]; exact h i
    refine (G.rowsAt_aux j₀ (.x i) T (Set.toFinite _) ?_).trans (Nat.add_le_add_right ht _)
    intro j he
    simpa [T,rect] using he
  | s | t | u =>
    refine (G.rowsAt_aux j₀ _ {j₀} (finite_singleton _) ?_).trans (by simp)
    intro j he
    by_cases hj : j = j₀ <;> simp [hj,rect] at he ⊢

theorem testedAt_pair [Finite V] (j₀ : V)
    (h : ∀ i, Nat.card {j // ((G.gate j).band i).isSome = true} ≤ 2)
    (h₀ : ∃ i, G.gate j₀ = .unary i)
    (x : L E ⊕ R V) (hx : x ∉ badLabels E V) : G.testedAt j₀ x ≤ 5 := by
  cases x with
  | inl l =>
    simp only [badLabels_left,not_or] at hx
    exact G.rowsAt_pair j₀ h l hx.1 hx.2
  | inr k =>
    simp only [badLabels_right,not_or] at hx
    exact G.colsAt_sharp j₀ h₀ k hx.1 hx.2.1 hx.2.2

#print axioms rowsAt_pair
#print axioms testedAt_pair
end
end FreeNet.Network
