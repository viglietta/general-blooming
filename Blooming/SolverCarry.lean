import SolverDegree

namespace Bridge.Workspace

def digit (a n : ℕ) := (a / 2^n) % 2

def carry (col : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (carry col n + col n)/2

def outBit (col : ℕ → ℕ) (n : ℕ) := (carry col n + col n)%2

def addCol (a b n : ℕ) := digit a n + digit b n

def mulCol (a b n : ℕ) := ∑ j ∈ Finset.range (n+1), digit a j * digit b (n-j)

theorem digit_le (a n : ℕ) : digit a n ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))

theorem addCol_le (a b n : ℕ) : addCol a b n ≤ 2 :=
  Nat.add_le_add (digit_le a n) (digit_le b n)

theorem mulCol_le (a b n : ℕ) : mulCol a b n ≤ n+1 := by
  calc
    _ ≤ ∑ _j ∈ Finset.range (n+1), (1 : ℕ) :=
      Finset.sum_le_sum fun j _ => Nat.mul_le_mul (digit_le a j) (digit_le b (n-j))
    _ = n+1 := by simp

theorem carry_le {n B : ℕ} {col : ℕ → ℕ} (h : ∀ j < n, col j ≤ B) : carry col n ≤ B := by
  induction n with
  | zero => simp [carry]
  | succ n ih =>
    have hc := ih (fun j hj => h j (by omega))
    have hn := h n (by omega)
    rw [carry]
    omega

theorem digit_rec (a n : ℕ) : a / 2^n = digit a n + 2 * (a / 2^(n+1)) := by
  unfold digit
  rw [pow_succ, ← Nat.div_div_eq_div_mul]
  exact (Nat.mod_add_div _ _).symm

theorem column_quotient (a : ℕ) (col acc : ℕ → ℕ)
    (init : acc 0 = a) (step : ∀ n, acc n = col n + 2 * acc (n+1)) (n : ℕ) :
    a / 2^n = carry col n + acc n := by
  induction n with
  | zero => simp [init,carry]
  | succ n ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ih, step n, carry]
    omega

theorem digit_columns (a : ℕ) (col acc : ℕ → ℕ)
    (init : acc 0 = a) (step : ∀ n, acc n = col n + 2 * acc (n+1)) (n : ℕ) :
    digit a n = outBit col n := by
  unfold digit outBit
  rw [column_quotient a col acc init step n, step n]
  omega

theorem digit_add (a b n : ℕ) : digit (a+b) n = outBit (addCol a b) n := by
  apply digit_columns _ _ (fun j => a / 2^j + b / 2^j) (by simp) _ n
  intro j
  unfold addCol
  rw [digit_rec a j,digit_rec b j]
  omega

def mulSuffix (a b n : ℕ) :=
  (a / 2^n) * b + ∑ j ∈ Finset.range n, digit a j * (b / 2^(n-j))

theorem mulSuffix_step (a b n : ℕ) :
    mulSuffix a b n = mulCol a b n + 2 * mulSuffix a b (n+1) := by
  have front : mulSuffix a b n =
      2 * ((a / 2^(n+1)) * b) +
        ∑ j ∈ Finset.range (n+1), digit a j * (b / 2^(n-j)) := by
    unfold mulSuffix
    rw [Finset.sum_range_succ, digit_rec a n, Nat.add_mul, Nat.mul_assoc]
    simp only [Nat.sub_self, pow_zero, Nat.div_one]
    ac_rfl
  have split : (∑ j ∈ Finset.range (n+1), digit a j * (b / 2^(n-j))) =
      mulCol a b n +
        2 * ∑ j ∈ Finset.range (n+1), digit a j * (b / 2^(n+1-j)) := by
    unfold mulCol
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [digit_rec b (n-j), show n-j+1 = n+1-j by omega, Nat.mul_add,
      Nat.mul_left_comm (digit a j) 2]
  rw [front,split,mulSuffix,Nat.mul_add]
  ac_rfl

theorem digit_mul (a b n : ℕ) : digit (a*b) n = outBit (mulCol a b) n :=
  digit_columns _ _ (mulSuffix a b) (by simp [mulSuffix]) (mulSuffix_step a b) n

#print axioms digit_add
#print axioms digit_mul
#print axioms carry_le

end Bridge.Workspace
