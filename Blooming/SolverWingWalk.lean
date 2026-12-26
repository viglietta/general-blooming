import SolverWingPattern

namespace TriangleTree.Comparisons.Pattern
open SaddleMount.AcyclicStress
noncomputable section

variable {E L R : Type} {l : E → L} {r : E → R}
    {x y z : L ⊕ R} {a b : ℕ}

theorem chain (h : Walk l r x y a) (k : Walk l r y z b) : Walk l r x z (a+b) := by
  induction k with
  | stay => exact h
  | forward e _ ih => exact .forward e ih
  | backward e _ ih => exact .backward e ih

theorem reverse (h : Walk l r x y a) : Walk l r y x a := by
  induction h with
  | stay => exact .stay _
  | @forward m e _ ih =>
    rw [Nat.add_comm]
    exact chain (.backward e (.stay _)) ih
  | @backward m e _ ih =>
    rw [Nat.add_comm]
    exact chain (.forward e (.stay _)) ih

variable {n : ℕ} (le : 18 ≤ n+1) (f : Small n ≃ L) (g : Large n ≃ R)

abbrev Route := Walk (f ∘ src le) (g ∘ dst)

theorem along_spine (i : Small n) : Route le f g (.inl (f 0)) (.inl (f i)) (2*i.val) := by
  obtain ⟨i,hi⟩ := i
  induction i with
  | zero => exact .stay _
  | succ i ih =>
    let k : Fin n := ⟨i,by omega⟩
    have path : Route le f g (.inl (f 0)) (.inl (f k.castSucc)) (2*i) := ih (by omega)
    change Route le f g _ _ (2*(i+1))
    rw [Nat.mul_succ]
    exact .backward (.inl k.succ : Edge n) (.forward (.inr (.inl k) : Edge n) path)

theorem root (v : L ⊕ R) :
    ∃ t ≤ 2*n+1, Route le f g (.inl (f 0)) v t := by
  cases v with
  | inl x =>
    obtain ⟨i,rfl⟩ := f.surjective x
    exact ⟨2*i.val,by have := i.isLt; omega,along_spine le f g i⟩
  | inr y =>
    obtain ⟨j,rfl⟩ := g.surjective y
    rcases j with j|j
    · exact ⟨2*j.val+1,by omega,.forward (.inl j : Edge n) (along_spine le f g j)⟩
    · exact ⟨2*j.val+1,by omega,.forward (.inr (.inr j) : Edge n) (along_spine le f g (j.castLE le))⟩

theorem connected (u v : L ⊕ R) : ∃ t ≤ 4*n+2, Route le f g u v t := by
  obtain ⟨a,ha,x⟩ := root le f g u
  obtain ⟨b,hb,y⟩ := root le f g v
  exact ⟨a+b,by omega,chain (reverse x) y⟩

#print axioms connected
end
end TriangleTree.Comparisons.Pattern
