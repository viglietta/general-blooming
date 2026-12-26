import SolverTreeRooted

namespace TriangleTree.Growth
open Relation Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 180000

namespace Rooted
variable {ι κ : Type} (T : Rooted ι)

def pivot (c : ι) (_h : T.step c T.root) : Rooted ι where
  root := c
  parent i := if i = T.root then c else T.parent i
  rank i := if i = c then 0 else T.rank i + 1
  small := ite_eq_left rfl
  drops i a := by
    rw [ite_eq_right a]
    by_cases e : i = T.root
    · rw [ite_eq_left e,ite_eq_left rfl]; omega
    rw [ite_eq_right e]
    have := T.drops i e
    split <;> omega

theorem pivot_step (c : ι) (h : T.step c T.root) (i j : ι) :
    (T.pivot c h).step i j ↔
      (i = T.root ∧ j = c) ∨ (i ≠ c ∧ T.step i j) := by
  simp only [step,pivot]
  by_cases a : i = T.root
  · subst i; simp [Ne.symm h.1,eq_comm]
  simp [a]

theorem pivot_edges (c : ι) (h : T.step c T.root) (i j : ι) :
    (T.pivot c h).adj i j ↔ T.adj i j := by
  rw [adj,pivot_step,pivot_step,adj]
  constructor
  · rintro ((⟨rfl,rfl⟩|⟨_,a⟩)|(⟨rfl,rfl⟩|⟨_,a⟩))
    · exact .inr h
    · exact .inl a
    · exact .inl h
    exact .inr a
  rintro (a|a)
  · by_cases e : i = c
    · exact .inr (.inl ⟨a.2.symm.trans ((congrArg T.parent e).trans h.2),e⟩)
    exact .inl (.inr ⟨e,a⟩)
  by_cases e : j = c
  · exact .inl (.inl ⟨a.2.symm.trans ((congrArg T.parent e).trans h.2),e⟩)
  exact .inr (.inr ⟨e,a⟩)

def rename (e : ι ≃ κ) : Rooted κ where
  root := e T.root
  parent i := e (T.parent (e.symm i))
  rank i := T.rank (e.symm i)
  small := by simp [T.small]
  drops i a := by
    simp only [Equiv.symm_apply_apply]
    exact T.drops _ (fun h => a (e.symm_apply_eq.mp h))

theorem renamed (e : ι ≃ κ) (i j : ι) :
    (T.rename e).step (e i) (e j) ↔ T.step i j := by simp [step,rename]

#print axioms pivot_edges
#print axioms renamed
end Rooted
end
end TriangleTree.Growth
