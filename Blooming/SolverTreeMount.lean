import SolverTreeRooted

namespace TriangleTree.Growth
open Relation Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 180000

namespace Rooted
variable {ι κ : Type} {ν : κ → Type} (T : Rooted ι)
   (F : ∀ k : κ, Rooted (ν k)) (port : κ → ι)

def mountParent : ι ⊕ (Σ k, ν k) → ι ⊕ (Σ k, ν k)
  | .inl i => .inl (T.parent i)
  | .inr ⟨k,j⟩ => if j = (F k).root then .inl (port k) else .inr ⟨k,(F k).parent j⟩

def mountRank : ι ⊕ (Σ k, ν k) → ℕ
  | .inl i => T.rank i
  | .inr ⟨k,j⟩ => T.rank (port k) + 1 + (F k).rank j

def mount : Rooted (ι ⊕ (Σ k, ν k)) where
  root := .inl T.root
  parent := T.mountParent F port
  rank := T.mountRank F port
  small := T.small
  drops := by
    rintro (i|⟨k,j⟩) a
    · exact T.drops i (fun h => a (congrArg Sum.inl h))
    rw [mountParent,mountRank]
    split
    · rw [mountRank]; omega
    next e =>
      rw [mountRank]
      exact Nat.add_lt_add_left ((F k).drops j e) _

theorem mount_main (i j : ι) :
    (T.mount F port).step (.inl i) (.inl j) ↔ T.step i j := by simp [step,mount,mountParent]

theorem mount_link (k : κ) (j : ν k) (i : ι) :
    (T.mount F port).step (.inr ⟨k,j⟩) (.inl i) ↔ j = (F k).root ∧ port k = i := by
  by_cases e : j = (F k).root <;> simp [step,mount,mountParent,e]

theorem mount_local (k : κ) (i j : ν k) :
    (T.mount F port).step (.inr ⟨k,i⟩) (.inr ⟨k,j⟩) ↔ (F k).step i j := by
  by_cases e : i = (F k).root <;> simp [step,mount,mountParent,e]

#print axioms mount_link
#print axioms mount_local
end Rooted
end
end TriangleTree.Growth
