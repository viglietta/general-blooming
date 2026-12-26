import SolverShellShiftLocate
import SolverShellShiftPanelRange

noncomputable section
namespace FreeNet.Distributed.DividerSpine.Cuts
set_option maxHeartbeats 300000

variable {q : ℕ} {C : Chain} (A : Cuts C q) {k j : ℕ}

def startAt (k : ℕ) := if k = 0 then 0 else A.stopAt (k-1)+1
def block (s : Bool) (k : ℕ) := C.runTo s (A.startAt k) (A.stopAt k)
def seamIndex (k : ℕ) := 2*(A.stopAt k - A.startAt k)+1+1

theorem start_zero : A.startAt 0 = 0 := rfl
theorem start_succ (i : Fin q) : A.startAt (i.val+1) = A.mark i + 1 := by
  simp only [startAt,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,A.stopAt_first]

theorem between (b : k ≤ q) (t : j ≤ C.n) (u : ∀ i : Fin q, i.val < k ↔ A.mark i < j) :
    A.startAt k ≤ j ∧ j ≤ A.stopAt k := by
  constructor
  · cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      let i : Fin q := ⟨k,b⟩
      change A.startAt (i.val+1) ≤ j
      rw [A.start_succ i]
      exact (u i).mp (Nat.lt_succ_self _)
  unfold stopAt
  split
  · rename_i h
    exact le_of_not_gt fun v => lt_irrefl k ((u ⟨k,h⟩).mpr v)
  exact t

theorem block_entry (i : Fin q) :
    (A.block false i.val).Has (A.seamIndex i.val) (A.beginPoint false i) := by
  unfold block seamIndex
  rw [A.stopAt_first]
  exact C.entry_address _ _ (A.within i)

theorem block_exit (i : Fin q) :
    (A.block true i.val).Has (A.seamIndex i.val+1) (A.endPoint true i) := by
  unfold block seamIndex
  rw [A.stopAt_first]
  exact C.exit_address _ _ (A.within i)

#print axioms between
#print axioms block_entry
end FreeNet.Distributed.DividerSpine.Cuts
