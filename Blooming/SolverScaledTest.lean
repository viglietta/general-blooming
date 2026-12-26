import SolverParamGrid
import SolverScaleAxesSpace

namespace Bridge.Workspace.ScaledTest
open FiniteDrawing.FiniteZero.Thom Finset
open Rewrite (weight)
noncomputable section

def scaled (n D : ℕ) (p : ℕ → Poly) (e : ℕ → ℕ → ℕ) (A : Poly) (l : ℕ) : Poly :=
  p l * A ^ (D+1 - weight n (e l))

def bound (D M E : ℕ) := M + (D+1)*E

def row (n D : ℕ) (p : ℕ → Poly) (e : ℕ → ℕ → ℕ) (A : Poly) (l j : ℕ) :=
  Companion.coeff (scaled n D p e A l) j

variable {n D L M E : ℕ} {p : ℕ → Poly} {e : ℕ → ℕ → ℕ} {A : Poly}
  {t v C : ℝ} {x y : ℕ → ℝ}

theorem scaled_degree (n D : ℕ) (e : ℕ → ℕ → ℕ) {l : ℕ}
    (hp : natDegree (p l) ≤ M) (ha : natDegree A ≤ E) :
    natDegree (scaled n D p e A l) ≤ bound D M E := by
  have pow := prod_degree (fun _ => A) (D+1 - weight n (e l)) E (fun _ _ => ha)
  simp only [prod_const,card_range] at pow
  exact (degree_mul_le _ _).trans
    (Nat.add_le_add hp (pow.trans (Nat.mul_le_mul_right E (Nat.sub_le _ _))))

theorem rescale (he : ∀ l < L, weight n (e l) ≤ D)
    (hy : ∀ i < n, y i = A.eval t * x i)
    (input : C * v = ∑ l ∈ range L, (p l).eval t * Polar.mon n x (e l)) :
    C * A.eval t ^ (D+1) * v = ∑ l ∈ range L, (scaled n D p e A l).eval t *
      Polar.mon n y (e l) := by
  rw [mul_comm C,mul_assoc,input,mul_sum]
  apply sum_congr rfl
  intro l hl
  have same : Polar.mon n y (e l) = Polar.mon n (fun i => A.eval t * x i) (e l) :=
    prod_congr rfl fun i hi => by rw [hy i (mem_range.mp hi)]
  have power : A.eval t ^ (D+1) = A.eval t ^ (D+1 - weight n (e l)) *
      A.eval t ^ weight n (e l) := by
    rw [← pow_add,Nat.sub_add_cancel ((he l (mem_range.mp hl)).trans (Nat.le_succ _))]
  rw [same,Param.Interp.mon_scale,scaled,Polynomial.eval_mul,Polynomial.eval_pow,power]
  ring

theorem expanded (he : ∀ l < L, weight n (e l) ≤ D)
    (hp : ∀ l < L, natDegree (p l) ≤ M) (ha : natDegree A ≤ E)
    (int : ∀ l < L, Companion.Integral (scaled n D p e A l))
    (hy : ∀ i < n, y i = A.eval t * x i)
    (input : C * v = ∑ l ∈ range L, (p l).eval t * Polar.mon n x (e l)) :
    C * A.eval t ^ (D+1) * v =
      ∑ l ∈ range L, ∑ j ∈ range (bound D M E + 1),
        (row n D p e A l j : ℝ) * t ^ j * Polar.mon n y (e l) := by
  rw [rescale he hy input]
  apply sum_congr rfl
  intro l hl
  have lt := mem_range.mp hl
  rw [eval_value (scaled_degree n D e (p:=p) (l:=l) (hp l lt) ha),value,sum_mul]
  exact sum_congr rfl fun j _ => by rw [row,(int l lt).cast]

end
#print axioms expanded
end Bridge.Workspace.ScaledTest
