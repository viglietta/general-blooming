import SolverTriangularSymbolic
import SolverTriangularSample
import SolverParamSplit

namespace Bridge.Workspace.Triangular.Symbolic
open Complexity Rewrite Finset FiniteDrawing.FiniteZero LeanCanny.ETR
open Bridge.Emit (ones)
noncomputable section

theorem coeff_deg (k M : ℕ) (c : Polar.Table) (a b : ℕ) :
    Degree (k*M) (fun z : Fin k → ℝ => Param.coeff M c z a b) := by
  apply Box.sum (fun u z => (c (a*(M+1)^k+u) b : ℝ) *
    Polar.mon k (extend z) (digits M u)) _ (range ((M+1)^k))
  intro u
  simpa only [Nat.zero_add] using
    (Degree.const (c (a*(M+1)^k+u) b : ℝ)).mul (digit_degree k M u)

def test (k M H : ℕ) (c : Polar.Table) (a b t : ℕ) : ℤ :=
  ∑ u ∈ range ((M+1)^k), c (a*(M+1)^k+u) b *
    ∏ j ∈ range k, (digits H t j : ℤ) ^ digits M u j

theorem test_eq (k M H : ℕ) (c : Polar.Table) (a b t : ℕ) :
    Param.coeff M c (Grid.point (Fin.val (n:=k)) H t) a b = (test k M H c a b t : ℝ) := by
  simp only [Param.coeff,test,Int.cast_sum,Int.cast_mul,Int.cast_prod,Int.cast_pow,Int.cast_natCast]
  refine sum_congr rfl fun u _ => congrArg (_ * ·) ?_
  exact prod_congr rfl fun j hj => by simp [Formula.extend,Grid.point,mem_range.mp hj]

variable {X : Type} {s : X → Word} {k M H a b t : X → ℕ} {c : X → Polar.Table}

theorem test_access (hk : Space s (fun x => ones (k x))) (hM : Short s M)
    (hH : Short s H) (hc : Walk.Entries s c) (ha : Short s a) (hb : Short s b)
    (ht : Short s t) :
    ExactInt s (fun x => test (k x) (M x) (H x) (c x) (a x) (b x) (t x)) := by
  have size := hM.succ.radixPow hk
  let F (x : X) (u : ℕ) := c x (a x*(M x+1)^k x+u) (b x) *
    ∏ j ∈ range (k x), (digits (H x) (t x) j : ℤ) ^ digits (M x) u j
  have row : IntFamily s F := by
    intro Y v x u ctx hu
    have mul : IntFamily v (fun y j =>
        (digits (H (x y)) (t (x y)) j : ℤ) ^ digits (M (x y)) (u y) j) := by
      intro Z w y j hy hj
      have z := ctx.lift y hy
      exact (digits_space (hH.lift (x ∘ y) z) (ht.lift (x ∘ y) z) hj).exactInt.pow
        (digits_space (hM.lift (x ∘ y) z) (hu.lift y hy) hj)
    exact (hc x ctx (((ha.mul size).lift x ctx).add hu) (hb.lift x ctx)).mul
      (mul.prod ((Short.ofUnary hk).lift x ctx))
  exact row.sum size

#print axioms coeff_deg
#print axioms test_access
end
end Bridge.Workspace.Triangular.Symbolic
