import DividerTree

namespace TriangleTree.Growth
open Relation Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 180000

structure Rooted (ι : Type) where
  root : ι
  parent : ι → ι
  rank : ι → ℕ
  small : rank root = 0
  drops : ∀ i, i ≠ root → rank (parent i) < rank i

namespace Rooted

variable {ι : Type} (T : Rooted ι) {i j : ι}

def step (i j : ι) := i ≠ T.root ∧ T.parent i = j
def adj (i j : ι) := T.step i j ∨ T.step j i

theorem lower (s : T.step i j) : T.rank j < T.rank i := by
  obtain ⟨h,rfl⟩ := s
  exact T.drops i h

theorem step_up (x : ι) (h : x ≠ T.root) : T.adj x (T.parent x) := .inl ⟨h,rfl⟩

theorem no_loop (i : ι) : ¬ T.adj i i := by
  rintro (h|h) <;> exact Nat.lt_irrefl _ (T.lower h)

theorem rooted (x : ι) : ReflTransGen T.adj x T.root := by
  by_cases h : x = T.root
  · rw [h]
  exact .head (T.step_up x h) (rooted (T.parent x))
termination_by T.rank x
decreasing_by exact T.drops x h

theorem reverse {s : ι → ι → Prop} (symm : ∀ {x y}, s x y → s y x)
    (p : ReflTransGen s i j) : ReflTransGen s j i := by
  induction p with
  | refl => exact .refl
  | tail _ h ih => exact .head (symm h) ih

theorem connected (i j : ι) : ReflTransGen T.adj i j :=
  (T.rooted i).trans (reverse (fun h => Or.symm h) (T.rooted j))

theorem acyclic [Fintype ι] (f : ℕ → ι) (walk : ∀ i, T.adj (f i) (f (i+1))) :
    ∃ i, f i = f (i+2) := by
  by_contra! back
  have rise : ∃ i, T.step (f (i+1)) (f i) := by
    by_contra! down
    have h (i : ℕ) : T.rank (f i) + i ≤ T.rank (f 0) := by
      induction i with
      | zero => exact le_rfl
      | succ i ih =>
        have l := T.lower ((walk i).resolve_right (down i))
        omega
    have := h (T.rank (f 0)+1)
    omega
  obtain ⟨k,w⟩ := rise
  have up (i : ℕ) : T.step (f (k+i+1)) (f (k+i)) ∧
      i ≤ T.rank (f (k+i)) := by
    induction i with
    | zero => exact ⟨w,Nat.zero_le _⟩
    | succ i ih =>
      have a := T.lower ih.1
      refine ⟨?_,by rw [← Nat.add_assoc]; omega⟩
      apply (walk (k+i+1)).resolve_left
      intro d
      exact back (k+i) (ih.1.2.symm.trans d.2)
  let m := Finset.univ.sup T.rank
  have q : T.rank (f (k+(m+1))) ≤ m :=
    Finset.le_sup (f:=T.rank) (Finset.mem_univ _)
  exact Nat.not_succ_le_self m ((up (m+1)).2.trans q)

#print axioms connected
#print axioms acyclic
end Rooted
end
end TriangleTree.Growth
