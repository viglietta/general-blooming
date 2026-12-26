import SolverTriangularPrefix

namespace Bridge.Workspace.Triangular.Menu
open Complexity FiniteDrawing.FiniteZero
open Bridge.Emit (ones)
noncomputable section

variable {n i : ℕ}

def pick (pos : 0 < n) (j : ℕ) : Fin n := ⟨j%n,Nat.mod_lt _ pos⟩

def gather (pos : 0 < n) (m : Fin n → Menu i) (R : ℕ)
    (le : ∀ a, (m a).deg ≤ R) : Menu i where
  count := R*n
  deg := R
  eqn j := if j/n < (m (pick pos j)).count then (m (pick pos j)).eqn (j/n) else fun _ _ => 0
  grid j := if j/n < (m (pick pos j)).count then (m (pick pos j)).grid (j/n) else fun _ _ => 0
  degree j k hi := by
    by_cases h : j/n < (m (pick pos j)).count
    · simp only [h,↓reduceIte]
      exact ((m (pick pos j)).degree (j/n) k hi).raise (le _)
    · simp only [h,↓reduceIte]
      exact (Degree.const _).raise (Nat.zero_le _)
  sample j H t := by
    by_cases h : j/n < (m (pick pos j)).count
    · simpa only [h,↓reduceIte] using (m (pick pos j)).sample (j/n) H t
    · simp [h]

theorem root_gather {R : ℕ} {m : Fin n → Menu i} {pos : 0 < n}
    {le : ∀ a, (m a).deg ≤ R} (cap : ∀ a, (m a).count ≤ R) {z : Fin i → ℝ} {v : ℝ} :
    (gather pos m R le).Root z v ↔ ∃ a, (m a).Root z v := by
  constructor
  · rintro ⟨j,_,⟨u,ne⟩,h⟩
    by_cases lt : j/n < (m (pick pos j)).count
    · simp only [gather,lt,↓reduceIte] at ne h
      exact ⟨pick pos j,_,lt,⟨u,ne⟩,h⟩
    simp [gather,lt] at ne
  · rintro ⟨a,j,hj,ok⟩
    let w := a.val+j*n
    have f : pick pos w = a := Fin.ext (by
      change w%n = a.val
      rw [show w = a.val+j*n from rfl,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt a.isLt])
    have d : w/n = j := by
      rw [show w = a.val+j*n from rfl,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt a.isLt,zero_add]
    have lt : w < R*n := (Nat.div_lt_iff_lt_mul pos).mp (d.trans_lt (hj.trans_le (cap a)))
    exact ⟨w,lt,by simpa only [gather,d,f,hj,↓reduceIte] using ok⟩

#print axioms root_gather
end
end Bridge.Workspace.Triangular.Menu
