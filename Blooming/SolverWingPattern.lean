import SolverWingPermutation

namespace TriangleTree.Comparisons.Pattern
open Finset
open scoped Classical
noncomputable section

abbrev Small (n : ℕ) := Fin (n+1)
abbrev Large (n : ℕ) := Fin (n+1) ⊕ Fin 18
abbrev Edge (n : ℕ) := Fin (n+1) ⊕ Fin n ⊕ Fin 18

variable {n : ℕ} (le : 18 ≤ n+1)
theorem count : Fintype.card (Edge n) + 1 =
    Fintype.card (Small n) + Fintype.card (Large n) := by
  simp only [Edge,Small,Large,Fintype.card_sum,Fintype.card_fin]
  omega

def src : Edge n → Small n
  | .inl i => i
  | .inr (.inl i) => i.castSucc
  | .inr (.inr k) => k.castLE le

def dst : Edge n → Large n
  | .inl i => .inl i
  | .inr (.inl i) => .inl i.succ
  | .inr (.inr k) => .inr k

def cols (i : Small n) : Finset (Large n) :=
  {.inl i, .inl ⟨min (i.val+1) n,by omega⟩, .inr ⟨min i.val 17,by omega⟩}

def rows : Large n → Finset (Small n)
  | .inl i => {i, ⟨i.val-1,by omega⟩}
  | .inr k => {k.castLE le}

theorem size_cols (i : Small n) : (cols i).card ≤ 3 := by
  unfold cols
  exact (card_insert_le _ _).trans (Nat.succ_le_succ
    ((card_insert_le _ _).trans (by rw [card_singleton])))

theorem size_rows (j : Large n) : (rows le j).card ≤ 2 := by
  cases j with
  | inl i => exact (card_insert_le _ {_}).trans (by rw [card_singleton])
  | inr k => simp [rows]

theorem adjacency (e : Edge n) : dst e ∈ cols (src le e) ∧ src le e ∈ rows le (dst e) := by
  rcases e with i|i|k
  · simp [cols,rows,src,dst]
  · simp [cols,rows,src,dst,Fin.ext_iff]
  · simp [cols,rows,src,dst,Nat.min_eq_left (show k.val ≤ 17 from by omega)]

#print axioms adjacency
end
end TriangleTree.Comparisons.Pattern
