import SolverTriangularPlain
import SolverRationalGrid

namespace Bridge.Workspace.Triangular.Dense
open Finset Rewrite FiniteDrawing.FiniteZero Thom Rational
noncomputable section

def eval (k d : ℕ) (c : ℕ → ℤ) (z : ℕ → ℝ) :=
  ∑ u ∈ range ((d+1)^k), (c u : ℝ) * ∏ j ∈ range k, z j ^ digits d u j

def clear {A : Type} [CommRing A] (k d : ℕ) (c : ℕ → ℤ) (z : ℕ → A) (y : A) :=
  ∑ u ∈ range ((d+1)^k), (c u : A) * ∏ j ∈ range k,
    z j ^ digits d u j * y ^ (2*d - digits d u j)

def cost (k d b : ℕ) := k*(d*b+2*d*b)

theorem sign (k d : ℕ) (c : ℕ → ℤ) (z : ℕ → ℝ) {y : ℝ} (ne : y ≠ 0) :
    signed (clear k d c z y) = signed (eval k d c (fun j => z j / y)) := by
  have eq (u j : ℕ) : z j ^ digits d u j * y ^ (2*d - digits d u j) =
      (z j / y)^digits d u j * y^(2*d) := by
    have le : digits d u j ≤ d := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
    rw [div_pow,div_mul_eq_mul_div,eq_div_iff (pow_ne_zero _ ne),mul_assoc,
      ← pow_add,Nat.sub_add_cancel (by omega)]
  have val : clear k d c z y = eval k d c (fun j => z j / y) * (y^(2*d))^k := by
    simp only [clear,eval,eq,prod_mul_distrib,prod_const,card_range,sum_mul,mul_assoc]
  have pos : 0 < y^(2*d) := by rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero ne) _
  rw [val,signed_mul,signed_pos (pow_pos pos k),mul_one]

theorem cast (k d : ℕ) (c z : ℕ → ℤ) (y : ℤ) :
    ((clear k d c z y : ℤ) : ℝ) = clear k d c (fun j => (z j : ℝ)) (y : ℝ) := by
  simp only [clear,Int.cast_sum,Int.cast_mul,Int.cast_prod,Int.cast_pow,Int.cast_id]

theorem bounded (k d : ℕ) (c : ℕ → ℤ) {b : ℕ} {z : ℕ → ℝ → ℝ} {y : ℝ → ℝ}
    (hz : ∀ i, Bounded b (z i)) (hy : Bounded b y) :
    Bounded (cost k d b) (fun x => clear k d c (fun j => z j x) (y x)) := by
  let m (u j : ℕ) (x : ℝ) := (z j x)^digits d u j * (y x)^(2*d - digits d u j)
  have each (u j : ℕ) : Bounded (d*b+2*d*b) (m u j) := by
    have le : digits d u j ≤ d := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
    exact (((hz j).pow _).mono (Nat.mul_le_mul_right _ le)).mul
      ((hy.pow _).mono (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
  have product (u r : ℕ) : Bounded (r*(d*b+2*d*b)) (fun x => ∏ j ∈ range r, m u j x) := by
    induction r with
    | zero => simpa using Bounded.const 1
    | succ r ih => simpa only [prod_range_succ,Nat.succ_mul] using ih.mul (each u r)
  apply Bounded.sum (v:=fun u x => (c u : ℝ) * ∏ j ∈ range k, m u j x)
  intro u
  simpa only [Nat.zero_add,cost] using (Bounded.const (c u : ℝ)).mul (product u k)

#print axioms sign
#print axioms bounded
end
end Bridge.Workspace.Triangular.Dense
