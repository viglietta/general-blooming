import SolverTreeJoin
import SolverTreeMount

namespace TriangleTree.Growth
open Relation Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 180000

namespace Rooted
variable {ι κ : Type} {ν : κ → Type} (T : Rooted ι) (S : Rooted κ)
    (F : ∀ k : κ, Rooted (ν k)) (port : κ → ι) (p : ι)

theorem on_join (P : ι ⊕ κ → ι ⊕ κ → Prop)
    (l : ∀ i j, T.step i j → P (.inl i) (.inl j))
    (r : ∀ i j, S.step i j → P (.inr i) (.inr j))
    (b : P (.inr S.root) (.inl p)) (i j) (w : (T.join S p).step i j) : P i j := by
  rcases w with ⟨ne,rfl⟩
  cases i with
  | inl i => exact l _ _ ⟨fun e => ne (congrArg Sum.inl e),rfl⟩
  | inr j =>
    by_cases e : j = S.root
    · subst j; simpa only [join,Sum.elim_inr,ite_true] using b
    simp only [join,Sum.elim_inr,ite_eq_right e]
    exact r _ _ ⟨e,rfl⟩

theorem on_mount (P : ι ⊕ (Σ k, ν k) → ι ⊕ (Σ k, ν k) → Prop)
    (l : ∀ i j, T.step i j → P (.inl i) (.inl j))
    (r : ∀ k i j, (F k).step i j → P (.inr ⟨k,i⟩) (.inr ⟨k,j⟩))
    (b : ∀ k, P (.inr ⟨k,(F k).root⟩) (.inl (port k)))
    (i j) (w : (T.mount F port).step i j) : P i j := by
  rcases w with ⟨ne,rfl⟩
  rcases i with i|⟨k,j⟩
  · exact l _ _ ⟨fun e => ne (congrArg Sum.inl e),rfl⟩
  by_cases e : j = (F k).root
  · subst j; simpa only [mount,mountParent,ite_true] using b k
  simp only [mount,mountParent,ite_eq_right e]
  exact r k _ _ ⟨e,rfl⟩

theorem on_line (P : Fin 2 → Fin 2 → Prop) (b : P 1 0)
    (i j) (w : (line 1).step i j) : P i j := by
  rcases w with ⟨ne,rfl⟩
  change i ≠ 0 at ne
  have : i = 1 := (by decide : ∀ k : Fin 2, k ≠ 0 → k = 1) i ne
  subst i
  exact b

#print axioms on_join
#print axioms on_mount
end Rooted
end
end TriangleTree.Growth
