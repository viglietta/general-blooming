import SolverTensorAddress

namespace Bridge.Workspace.Polar

theorem box_growth (k b N : ℕ) :
    (b+N)^k * (b+N) ≤ b^k * (b+N) + k*N*(b+N)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ ≤ (b^k * (b+N) + k*N*(b+N)^k)*(b+N) := by
        rw [pow_succ (b+N)]
        exact Nat.mul_le_mul_right _ ih
      _ = b^(k+1)*(b+N) + k*N*(b+N)^(k+1) + b^k*(b+N)*N := by ring
      _ ≤ b^(k+1)*(b+N) + k*N*(b+N)^(k+1) + (b+N)^(k+1)*N := by
        apply Nat.add_le_add_left
        apply Nat.mul_le_mul_right
        rw [pow_succ (b+N)]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_add_right b N) _)
      _ = _ := by ring

def order (k d : ℕ) := 2*d^k
def extent (k d : ℕ) := 2*k*order k d
def cols (k M N : ℕ) := (M+1)^k * (N+1)

theorem box_twice {k b N : ℕ} (pos : 0 < b) (room : 2*k*N ≤ b) :
    (b+N)^k ≤ 2*b^k := by
  have e := box_growth k b N
  have r := Nat.mul_le_mul_right ((b+N)^k) room
  apply le_of_mul_le_mul_right _ (show 0 < b+N by omega)
  nlinarith [Nat.zero_le (N*(b+N)^k)]

theorem enough (k d : ℕ) :
    cells k d (extent k d + order k d) < cols k (extent k d) (order k d) := by
  let M := extent k d
  let N := order k d
  have twice : (M+1+N)^k ≤ 2*(M+1)^k :=
    box_twice (Nat.succ_pos M) (Nat.le_succ M)
  change (M+N+1)^k * d^k < (M+1)^k * (N+1)
  rw [show M+N+1 = M+1+N by omega]
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _ twice) ?_
  rw [mul_comm 2, mul_assoc, mul_add, mul_one]
  exact Nat.lt_add_of_pos_right (pow_pos (Nat.succ_pos M) k)

#print axioms enough
end Bridge.Workspace.Polar
