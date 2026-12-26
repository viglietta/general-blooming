import SolverTriangularMenu

namespace Bridge.Workspace.Triangular.Menu
open Complexity Rewrite FiniteDrawing.FiniteZero
open Bridge.Emit (ones)
noncomputable section

abbrev Book (k : ℕ) := ∀ i : Fin k, Menu i.val

def Chain {k : ℕ} (m : Book k) (z : ℕ → ℝ) := ∀ i : Fin k, (m i).Root (prev i.val z) (z i.val)

def select {k : ℕ} (m : Book k) (R u : ℕ) : Fixed.Laws k := fun i v =>
  if hi : i < k then
    (m ⟨i,hi⟩).eqn (digits R u i) (fun l => v ⟨l.val,l.isLt.trans hi⟩) (v ⟨i,hi⟩)
  else 0

def fetch {k : ℕ} (m : Book k) (pos : 0 < k) (R u i : ℕ) :=
  (m ⟨i%k,Nat.mod_lt _ pos⟩).grid (digits R u i) (R+1)

variable {k R : ℕ} {m : Book k} {z : ℕ → ℝ}

theorem line (m : Book k) (R u : ℕ) {i : ℕ} (hi : i < k) (z : ℕ → ℝ) (t : ℝ) :
    select m R u i (Fixed.atStep k z i t) =
      (m ⟨i,hi⟩).eqn (digits R u i) (prev i z) t := by
  have first : (fun l : Fin i => Fixed.atStep k z i t ⟨l.val,l.isLt.trans hi⟩) = prev i z := by
    funext l
    simp [prev,Fixed.atStep,l.isLt]
  rw [select,dite_eq_left hi,first]
  simp [Fixed.atStep]

theorem encode (size : ∀ i, (m i).count ≤ R) (path : Chain m z) :
    ∃ u < (R+1)^k, Fixed.LocalRoot k (select m R u) z := by
  unfold Chain Root at path
  choose j hj ok using path
  let a (l : ℕ) := if h : l < k then j ⟨l,h⟩ else 0
  have good (l : ℕ) (hl : l < k) : a l < R+1 := by
    rw [show a l = j ⟨l,hl⟩ by simp [a,hl]]
    exact ((hj _).trans_le (size _)).trans (Nat.lt_succ_self _)
  let u := Radix.pack (R+1) k a
  refine ⟨u,Radix.pack_lt _ _ _ (Nat.succ_pos _) good,?_⟩
  intro i hi
  have eq : digits R u i = j ⟨i,hi⟩ :=
    (Radix.get_pack _ _ _ (Nat.succ_pos _) good _ hi).trans (by simp [a,hi])
  simpa only [line m R u hi,eq] using ok ⟨i,hi⟩

theorem tested (pos : 0 < k) (height : ∀ i, (m i).deg ≤ R) (u : ℕ) :
    Fixed.Tested k (R+1) (select m R u) (fetch m pos R u) := by
  intro i hi
  rw [show select m R u i = fun v =>
      (m ⟨i,hi⟩).eqn (digits R u i) (fun l => v ⟨l.val,l.isLt.trans hi⟩) (v ⟨i,hi⟩)
    by funext v; simp only [select,dite_eq_left hi]]
  refine ⟨((m ⟨i,hi⟩).degree _ _ hi).raise (Nat.le_succ_of_le (height _)),?_⟩
  intro t _
  have eq : (⟨i%k,Nat.mod_lt _ pos⟩ : Fin k) = ⟨i,hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
  rw [fetch,eq]
  exact (m ⟨i,hi⟩).sample _ _ _

#print axioms encode
#print axioms tested
end
end Bridge.Workspace.Triangular.Menu
