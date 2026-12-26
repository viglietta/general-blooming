import SolverHitDefs
import SolverWalkCoeff

namespace Bridge.Workspace.Walk
open Complexity Finset

def splitAt (A : ℕ → ℕ → ℤ) (t i j : ℕ) :=
  if i ≤ t then if j < t then A i j else if j = t+1 then A i t else 0 else 0

theorem pow_left (m : ℕ) (M : ℕ → ℕ → ℤ) (n i j : ℕ) (hi : i < 2^m) (hj : j < 2^m) :
    pow m M (n+1) i j = ∑ k ∈ range (2^m), M i k * pow m M n k j := by
  rw [Nat.add_comm,pow_add _ _ _ _ _ _ hj,mul]
  exact sum_congr rfl fun k _ => by rw [pow_one _ _ _ _ hi]

theorem split_segment (m : ℕ) (A : ℕ → ℕ → ℤ) (t n i : ℕ)
    (ht : t+1 < 2^m) (hi : i ≤ t) :
    pow m (splitAt A t) n i (t+1) = segment A (range t) i t n := by
  induction n generalizing i with
  | zero => simp [pow,segment,show i ≠ t+1 by omega]
  | succ n ih =>
    cases n with
    | zero => simp [pow_one _ _ _ _ (show i < 2^m by omega),segment,splitAt,hi]
    | succ k =>
      have sink : pow m (splitAt A t) (k+1) (t+1) (t+1) = 0 := by
        rw [pow_left _ _ _ _ _ ht ht]
        simp [splitAt]
      rw [pow_left m _ (k+1) i (t+1) (by omega) ht,segment]
      refine Eq.trans (sum_subset (range_mono (by omega : t ≤ 2^m)) ?_).symm ?_
      · intro l _ h
        have le := mem_range.not.mp h
        by_cases e : l = t+1
        · rw [e,sink,mul_zero]
        · simp [splitAt,hi,le,e]
      · apply sum_congr rfl
        intro l hl
        have lt := mem_range.mp hl
        rw [ih l lt.le]
        simp [splitAt,hi,lt]

variable {X : Type} {s : X → Word} {A : X → ℕ → ℕ → ℤ} {t n : X → ℕ}

theorem Entries.segment_entry (h : Entries s A) (ht : Short s t) (hn : Short s n) :
    ExactInt s (fun x => segment (A x) (range (t x)) (t x) (t x) (n x)) := by
  obtain ⟨m,hm,bound⟩ := ht.succ.indexWidth
  have a : Entries s (fun x => splitAt (A x) (t x)) := by
    intro Y u x i j hx hi hj
    have k := ht.lift x hx
    have z := ExactInt.const u 0
    have tail := ExactInt.cond (hj.eq_bit k.succ) (h x hx hi k) z
    have row := ExactInt.cond (hj.lt_bit k) (h x hx hi hj) tail
    apply (ExactInt.cond (hi.le_bit k) row z).change
    intro y
    simp [splitAt]
  exact (a.power hm hn ht ht.succ (fun x => by have := bound x; omega) bound).change
    fun x => split_segment _ _ _ _ _ (bound x) le_rfl

#print axioms split_segment
#print axioms Entries.segment_entry
end Bridge.Workspace.Walk
