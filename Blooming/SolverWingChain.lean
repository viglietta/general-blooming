import SolverWingMean

namespace TriangleTree.Balance
open Finset
noncomputable section

structure Chain (n : ℕ) where
  line : ℕ → ℝ
  w : ℕ → ℝ
  positive : ∀ i < n, 0 < w i
  sum : ∑ i ∈ range n, w i = 1
  ordered : ∀ i j, i < j → j < n → line i < line j

namespace Chain
variable {n : ℕ} (C : Chain n)

def speed (i : ℕ) := 1 - (∑ j ∈ range i, C.w j) / 1001
def moment (i : ℕ) := C.line 0 - (∑ j ∈ range i, C.w j * C.line j) / 1001
def time (i : ℕ) := 1 / C.speed i
def place (i : ℕ) := C.moment i / C.speed i
def slope (i : ℕ) := C.line i * C.speed i - C.moment i
def atTime (i : ℕ) (t : ℝ) := C.line i - C.slope i * t

theorem fast (i : ℕ) : C.speed (i+1) = C.speed i - C.w i / 1001 := by
  rw [speed,speed,sum_range_succ]
  ring

theorem moment_step (i : ℕ) :
    C.moment (i+1) = C.moment i - C.w i * C.line i / 1001 := by
  rw [moment,moment,sum_range_succ]
  ring

theorem decreasing {i j : ℕ} (lt : i < j) (le : j ≤ n) : C.speed j < C.speed i := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [C.fast]
    have pos := C.positive j le
    rcases (Nat.le_of_lt_succ lt).eq_or_lt with e|l
    · rw [e]; linarith
    · linarith [ih l (by omega)]

theorem ends : C.time 0 = 1 ∧ C.time n = 1001/1000 ∧ C.slope 0 = 0 := by
  norm_num [time,speed,C.sum,slope,moment]

theorem pos {i : ℕ} (hi : i ≤ n) : 0 < C.speed i := by
  have h : 0 < C.speed n := by norm_num [speed,C.sum]
  rcases hi.eq_or_lt with e|lt
  · rwa [e]
  · exact h.trans (C.decreasing lt le_rfl)

theorem increasing {i j : ℕ} (lt : i < j) (le : j ≤ n) : C.time i < C.time j :=
  one_div_lt_one_div_of_lt (C.pos le) (C.decreasing lt le)

theorem touches {i : ℕ} (hi : i ≤ n) :
    C.atTime i (C.time i) = C.place i := by
  rw [atTime,time,slope,place]
  have h := (C.pos hi).ne'
  field_simp
  ring

theorem meets {i : ℕ} (hi : i < n) :
    C.atTime i (C.time (i+1)) = C.place (i+1) := by
  rw [atTime,time,slope,place]
  have h := (C.pos (i:=i+1) hi).ne'
  field_simp
  rw [C.fast,C.moment_step]
  ring

theorem step (i : ℕ) :
    C.slope (i+1) - C.slope i = (C.line (i+1) - C.line i) * C.speed (i+1) := by
  rw [slope,slope,C.fast,C.moment_step]
  ring

theorem steeper {i : ℕ} (hi : i+1 < n) : C.slope i < C.slope (i+1) := by
  apply sub_pos.mp
  rw [C.step]
  exact mul_pos (sub_pos.mpr (C.ordered i _ (Nat.lt_succ_self i) hi)) (C.pos hi.le)

#print axioms ends
#print axioms meets
#print axioms steeper
end Chain
end
end TriangleTree.Balance
