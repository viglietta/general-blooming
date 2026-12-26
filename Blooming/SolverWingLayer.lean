import SolverWingItinerary

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open Balance.Zigzag Book.Attach
namespace Strip
variable {n : ℕ} {X : Type} [DecidableEq X] (e : X ≃ Fin n)

def carries (j : Fin n) (p : ℕ) :=
  (j.val = 0 ∧ (p = 0 ∨ p = n)) ∨
  ∃ k : Cut n, j = after k ∧ (p = start k ∨ p = tip k ∨ p = stop k)

theorem first (h : 0 < n) : carries (root h) 0 ∧ carries (root h) n :=
  ⟨.inl ⟨rfl,.inl rfl⟩,.inl ⟨rfl,.inr rfl⟩⟩

theorem diagonal (k : Cut n) :
    (carries (before k) (start k) ∧ carries (after k) (start k)) ∧
    (carries (before k) (stop k) ∧ carries (after k) (stop k)) := by
  refine ⟨⟨?_,.inr ⟨k,rfl,.inl rfl⟩⟩,?_,.inr ⟨k,rfl,.inr (.inr rfl)⟩⟩
  all_goals
    by_cases z : k.val = 0
    · left
      simp [before,start,stop,z]
    let l : Cut n := ⟨k.val-1,by omega⟩
    right
    refine ⟨l,Fin.ext (by simp only [before,after,l]; omega),?_⟩
    simp only [tip,start,stop,l]
    split <;> omega

theorem attachment (i : Fin n) :
    carries (station i) i.val ∧ carries (station i) (i.val+1) := by
  have u := i.isLt
  by_cases h : n = 1
  · have a : (station i).val = 0 := by have := within i; simp only [station]; omega
    exact ⟨.inl ⟨a,.inl (by omega)⟩,.inl ⟨a,.inr (by omega)⟩⟩
  have m := i.isLt
  have p : 0 < depth i := by unfold depth; omega
  let j : Cut n := ⟨depth i - 1,by have := within i; omega⟩
  have e : station i = after j := Fin.ext (by simp only [station,after,j]; omega)
  constructor <;> right <;> refine ⟨j,e,?_⟩
  all_goals
    by_cases v : j.val % 2 = 0
    · simp only [tip,ite_eq_left v,start,stop]
      simp only [j,depth] at v ⊢
      omega
    simp only [tip,ite_eq_right v,start,stop]
    simp only [j,depth] at v ⊢
    omega

#print axioms diagonal
#print axioms attachment
end Strip
end TriangleTree.Crossing
