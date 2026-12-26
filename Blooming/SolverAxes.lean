import SolverDegreeBound
import SolverCritical

namespace FiniteDrawing.FiniteZero.Reciprocal
open LeanCanny.ETR Signs

variable (n : ℕ) (f : Formula)

def slot (i : Index n f) : ℕ :=
  Sum.elim (fun j => j.val) (fun j => n+j.val) i

theorem slot_lt (i : Index n f) : slot n f i < n + (tests f).length := by
  cases i <;> simp only [slot,Sum.elim_inl,Sum.elim_inr] <;> omega

theorem slot_inj : Function.Injective (slot n f) := by
  rintro (i|i) (j|j) h
  all_goals simp only [slot,Sum.elim_inl,Sum.elim_inr,Sum.inl.injEq,Sum.inr.injEq] at *
  all_goals omega

theorem slot_hit {k : ℕ} (h : k < n + (tests f).length) : ∃ i, slot n f i = k := by
  by_cases u : k < n
  · exact ⟨.inl ⟨k,u⟩,rfl⟩
  · exact ⟨.inr ⟨k-n,by omega⟩,Nat.add_sub_of_le (Nat.le_of_not_lt u)⟩

theorem env_slot (z : Index n f → ℝ) (i : Index n f) :
    env n f (unpack n f z) (slot n f i) = z i := by
  cases i with
  | inl j => simp [slot,env,unpack]
  | inr j => exact env_right n f (unpack n f z) j

theorem env_unused (z : Index n f → ℝ) {k : ℕ} (h : n + (tests f).length ≤ k) :
    env n f (unpack n f z) k = 0 := by
  have a : ¬k < n := by omega
  have b : ¬k-n < (tests f).length := by omega
  simp [env,Formula.extend,a,b]

theorem env_axis (j : Index n f) (z : Index n f → ℝ) (t : ℝ) :
    env n f (unpack n f (Slope.axis j z t)) =
      Slope.axis (slot n f j) (env n f (unpack n f z)) t := by
  funext k
  rcases lt_or_ge k (n + (tests f).length) with h|h
  · obtain ⟨i,rfl⟩ := slot_hit n f h
    rw [env_slot]
    by_cases e : i = j <;> simp [Slope.axis,env_slot,(slot_inj n f).eq_iff,e]
  · have ne : k ≠ slot n f j := (slot_lt n f j).trans_le h |>.ne'
    rw [env_unused n f _ h,Slope.axis,ite_eq_right ne,env_unused n f _ h]

#print axioms slot_lt
#print axioms slot_inj
#print axioms env_axis
end FiniteDrawing.FiniteZero.Reciprocal
