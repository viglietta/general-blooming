import SolverShortSize
import SolverShortExtra

namespace Bridge.Workspace.RunClock
open Complexity
noncomputable section

def limit (n : ℕ) := (n+1) * 2^n

theorem shorten {f : Word → Word} {a b : Word} {n : ℕ}
    (within : ∀ j, (f^[j] a).length ≤ n) (hit : ∃ j, f^[j] a = b)
    (fixed : f b = b) :
    f^[limit n] a = b := by
  classical
  let m := Nat.find hit
  have last : f^[m] a = b := Nat.find_spec hit
  have distinct (j k : ℕ) (lt : j < k) (le : k ≤ m)
      (eq : f^[j] a = f^[k] a) : False := by
    have e : f^[m-k+j] a = b := by
      rw [Function.iterate_add_apply,eq,← Function.iterate_add_apply,Nat.sub_add_cancel le,last]
    have h : m ≤ m-k+j := Nat.find_min' hit e
    omega
  let code (j : Fin m) : Fin (n+1) × Fin (2^n) :=
    (⟨_,Nat.lt_succ_of_le (within j.val)⟩,
      ⟨_,(counter_bound (f^[j.val] a)).trans_le (Nat.pow_le_pow_right (by decide) (within _))⟩)
  have inj : Function.Injective code := by
    intro i j eq
    have el : (f^[i.val] a).length = (f^[j.val] a).length := congrArg (fun p => p.1.val) eq
    have ev : Controller.value (f^[i.val] a) = Controller.value (f^[j.val] a) :=
      congrArg (fun p => p.2.val) eq
    have same : f^[i.val] a = f^[j.val] a :=
      (counter_roundtrip _).trans (by rw [el,ev,← counter_roundtrip])
    rcases lt_trichotomy i.val j.val with l|e|r
    · exact (distinct _ _ l j.isLt.le same).elim
    · exact Fin.ext e
    · exact (distinct _ _ r i.isLt.le same.symm).elim
  have le : m ≤ limit n := by
    simpa [limit] using Fintype.card_le_of_injective code inj
  have more (k : ℕ) : f^[k] b = b := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',ih,fixed]
  exact (show f^[limit n - m + m] a = b by
    rw [Function.iterate_add_apply,last,more]) |> fun e => by rwa [Nat.sub_add_cancel le] at e

def tick (step : Word → Word) (n : ℕ) (w : Word) :=
  if w.headD false then w else (step w.tail).take n

def start (n : ℕ) (x : Word) := (false :: x).take n

theorem small (step : Word → Word) (n : ℕ) (x : Word) (j : ℕ) :
    ((tick step n)^[j] (start n x)).length ≤ n := by
  induction j with
  | zero => simp [start]
  | succ j ih =>
    rw [Function.iterate_succ_apply',tick]
    split
    · exact ih
    · simp

theorem correct {step : Word → Word} {n : ℕ} {x y : Word} (h : Run step n x y) :
    (tick step (n+1))^[limit (n+1)] (start (n+1) x) = true :: y := by
  apply shorten (small step (n+1) x) _ (by simp [tick])
  induction h with
  | @done x y a b e =>
    refine ⟨1,?_⟩
    have hx : (false :: x).length ≤ n+1 := Nat.succ_le_succ a
    have hy : (true :: y).length ≤ n+1 := Nat.succ_le_succ b
    simp [start,List.take_of_length_le hx,tick,e,List.take_of_length_le hy]
  | @next x y z a e _ ih =>
    obtain ⟨j,hj⟩ := ih
    refine ⟨j+1,?_⟩
    rw [Function.iterate_succ_apply]
    have hx : (false :: x).length ≤ n+1 := Nat.succ_le_succ a
    have first : tick step (n+1) (start (n+1) x) = start (n+1) y := by
      unfold start
      rw [List.take_of_length_le hx,tick,List.headD_cons,List.tail_cons,e]
      rfl
    rw [first,hj]

#print axioms shorten
#print axioms correct
end
end Bridge.Workspace.RunClock
