import SolverIDepend

namespace FiniteDrawing.FiniteZero

def bitBound (N h : ℕ) :=
  (2*((N^2+1)*(N+1)) + h*(N^2+N))*((N^2+N+1)*N)

theorem coeff_bits (N h : ℕ) : coeffBound N ((2^h)^(N^2+N)) ≤ 2^bitBound N h := by
  let a := 2*((N^2+1)*(N+1))
  let b := h*(N^2+N)
  have bound : a+1 ≤ 2^a := Nat.lt_two_pow_self
  have pos : 1 ≤ 2^b := Nat.one_le_two_pow
  unfold coeffBound bitBound
  rw [← Nat.pow_mul, Nat.pow_mul 2 (2*((N^2+1)*(N+1)) + h*(N^2+N))]
  apply Nat.pow_le_pow_left
  rw [Nat.pow_add]
  apply le_trans _ (Nat.mul_le_mul_right (2^b) bound)
  rw [Nat.add_mul a 1,one_mul]
  exact Nat.add_le_add_left pos _

private theorem add_one_le {a b : ℕ} (h : a ≤ 2^b) : a+1 ≤ 2^(b+1) := by
  rw [pow_succ]
  have : 1 ≤ 2^b := Nat.one_le_two_pow
  omega

private theorem mul_le {a b m n : ℕ} (h : a ≤ 2^m) (k : b ≤ 2^n) :
    a*b ≤ 2^(m+n) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul h k

private theorem add_le {a b m : ℕ} (h : a ≤ 2^m) (k : b ≤ 2^m) :
    a+b ≤ 2^(m+1) := by rw [pow_succ]; omega

theorem bits_exponential {N h k : ℕ} (hn : N ≤ 2^k) (hh : h ≤ 2^k) :
    bitBound N h ≤ 2^(6*k+6) := by
  have sq : N^2 ≤ 2^(k+k) := by rw [sq]; exact mul_le hn hn
  have n2 : N ≤ 2^(k+k) := hn.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have t := add_le sq n2
  have p := mul_le (show 2 ≤ 2^1 by decide) (mul_le (add_one_le sq) (add_one_le hn))
  have q := mul_le hh t
  have p' : 2*((N^2+1)*(N+1)) ≤ 2^(3*k+3) := by
    convert p using 2
    omega
  have q' : h*(N^2+N) ≤ 2^(3*k+3) := q.trans (Nat.pow_le_pow_right (by decide) (by omega))
  apply (mul_le (add_le p' q') (mul_le (add_one_le t) hn)).trans
  exact Nat.pow_le_pow_right (by decide) (by omega)

#print axioms coeff_bits
#print axioms bits_exponential
end FiniteDrawing.FiniteZero
