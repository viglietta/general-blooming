import DividerSpineIncidence

noncomputable section
namespace FreeNet.Distributed.DividerSpine.Cuts
open DividerTree (Support)
set_option maxHeartbeats 300000

variable {q : ℕ} {C : Chain} (A : Cuts C q) {k j : ℕ}

def stopAt (k : ℕ) := if h : k < q then A.mark ⟨k,h⟩ else C.n

theorem stopAt_le (k : ℕ) : A.stopAt k ≤ C.n := by
  unfold stopAt
  split
  · exact (A.within _).le
  exact le_rfl

theorem stopAt_first (i : Fin q) : A.stopAt i.val = A.mark i := by
  rw [stopAt,dite_eq_left i.isLt]

theorem stopAt_after (i : Fin q) : A.mark i < A.stopAt (i.val+1) := by
  unfold stopAt
  split
  · exact A.sorted (show i < (⟨i.val+1,by assumption⟩ : Fin q) from Nat.lt_succ_self _)
  exact A.within i

theorem stopAt_interior (h : A.stopAt k < C.n) :
    ∃ i : Fin q, k = i.val ∧ A.stopAt k = A.mark i := by
  by_cases t : k < q
  · exact ⟨⟨k,t⟩,rfl,A.stopAt_first ⟨k,t⟩⟩
  rw [stopAt,dite_eq_right t] at h
  exact (lt_irrefl _ h).elim

theorem atMost (t : j ≤ A.stopAt k) (i : Fin q) (hi : k ≤ i.val) : j ≤ A.mark i := by
  have u := lt_of_le_of_lt hi i.isLt
  rw [stopAt,dite_eq_left u] at t
  exact t.trans (A.sorted.monotone hi)

theorem span_zero (t : j ≤ A.stopAt 0) (i : Fin q) :
    i.val < 0 ↔ A.mark i < j :=
  iff_of_false (Nat.not_lt_zero _) (not_lt.mpr (A.atMost t i (Nat.zero_le _)))

theorem span_succ (i : Fin q) (u : A.mark i + 1 ≤ j) (t : j ≤ A.stopAt (i.val+1))
    (d : Fin q) : d.val < i.val+1 ↔ A.mark d < j := by
  constructor
  · intro h
    exact lt_of_le_of_lt (A.sorted.monotone (show d ≤ i from Nat.le_of_lt_succ h)) u
  exact fun h => lt_of_not_ge (fun v => h.not_ge (A.atMost t d v))

theorem previous (s : Bool) (d : Fin q) (p : Support q) (e : index s p = d.val)
    (t : index (!s) p = 0) : before s d = p := by
  cases s
  · exact index_ext ((index_before false d).trans e.symm)
      ((other_before (by decide : true ≠ false) d).trans t.symm)
  exact index_ext ((other_before (by decide : false ≠ true) d).trans t.symm)
    ((index_before true d).trans e.symm)

#print axioms span_succ
#print axioms previous
end FreeNet.Distributed.DividerSpine.Cuts
