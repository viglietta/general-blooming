import SolverParam
import SolverGridMachine
import SolverRationalClear

namespace Bridge.Workspace.Param
open LeanCanny.ETR Finset Rewrite
noncomputable section

def concat (k n : ℕ) (T x : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j < k then T j else if j < k+n then x (j-k) else 0

theorem concat_extend (k n : ℕ) (T x : ℕ → ℝ) :
    Formula.extend (fun j : Fin (k+n) => concat k n T x j.val) = concat k n T x := by
  funext j
  by_cases h : j < k+n
  · simp [Formula.extend,h]
  · simp [Formula.extend,h,concat,show ¬ j < k by omega]

namespace Interp

def param (k n D : ℕ) : Powers := fun _ v => Grid.exponent (k+n) D v
def spatial (k n D : ℕ) : Powers := fun _ v j => Grid.exponent (k+n) D v (k+j)
def sample (k n D : ℕ) (rhs : ℕ → Term) : Coefs :=
  fun i v => (rhs i).eval (Jet.coordinate (k+n) D v)
def mult (k n D : ℕ) (w : Coefs) : ℤ := Grid.scale D w ^ (k+n)
def coefficients (k n D : ℕ) (w : Coefs) (rhs : ℕ → Term) : Coefs :=
  fun i v => Grid.extract (k+n) D w (sample k n D rhs) i v *
    mult k n D w ^ (D - weight n (spatial k n D i v))

theorem spatial_le (k n D i v : ℕ) : weight n (spatial k n D i v) ≤ D := by
  have le := Grid.exponent_weight (k+n) D v
  rw [weight,sum_range_add] at le
  exact (Nat.le_add_left _ _).trans le

theorem degree (k n D : ℕ) : Degree k n D D ((D+1)^(k+n)) (param k n D) (spatial k n D) := by
  intro i _ v _
  refine ⟨spatial_le _ _ _ _ _,fun j hj => ?_⟩
  exact Nat.le_of_lt_succ (Grid.mono_lt _ D _ (Grid.exponent_weight (k+n) D v) j (by omega))

theorem split (k n D i v : ℕ) (T x : ℕ → ℝ) :
    (∏ j ∈ range (k+n), concat k n T x j ^ Grid.exponent (k+n) D v j) =
      Polar.mon k T (param k n D i v) * Polar.mon n x (spatial k n D i v) := by
  rw [prod_range_add]
  congr 1
  · exact prod_congr rfl (fun j hj => by simp [concat,mem_range.mp hj,param])
  · apply prod_congr rfl
    intro j hj
    simp [concat,spatial,mem_range.mp hj]

theorem sample_eq (k n D : ℕ) (rhs : ℕ → Term) (i v : ℕ) :
    (sample k n D rhs i v : ℝ) =
      (rhs i).eval (Formula.extend (Grid.point (Fin.val (n:=k+n)) D v)) := by
  rw [sample,FiniteDrawing.FiniteZero.Thom.Rational.eval_cast]
  apply congrArg (rhs i).eval
  funext j
  by_cases h : j < k+n <;> simp [Jet.coordinate,Formula.extend,h,Grid.point]

theorem recover {k n D : ℕ} {w : Coefs} (hw : Grid.Moments D w)
    (rhs : ℕ → Term) (i : ℕ)
    (h : FiniteDrawing.FiniteZero.Degree D
      (fun z : Fin (k+n) → ℝ => (rhs i).eval (Formula.extend z))) (T x : ℕ → ℝ) :
    (mult k n D w : ℝ) * (rhs i).eval (concat k n T x) =
      ∑ v ∈ range ((D+1)^(k+n)), (Grid.extract (k+n) D w (sample k n D rhs) i v : ℝ) *
        (Polar.mon k T (param k n D i v) * Polar.mon n x (spatial k n D i v)) := by
  have a := Grid.interpolation Formula.extend (Fin.val (n:=k+n))
    (fun j => j.isLt) (fun z j => by simp [Formula.extend])
    (fun j hj => ⟨⟨j,hj⟩,rfl⟩) h w hw (fun j => concat k n T x j.val)
  rw [concat_extend] at a
  rw [mult,Int.cast_pow,← a,Grid.interpolate]
  apply sum_congr rfl
  intro v _
  rw [split k n D i v]
  simp only [Grid.extract,Int.cast_sum,Int.cast_mul,sample_eq]

theorem mon_scale (n : ℕ) (e : ℕ → ℕ) (a : ℝ) (x : ℕ → ℝ) :
    Polar.mon n (fun j => a * x j) e = a ^ weight n e * Polar.mon n x e := by
  simp only [Polar.mon,mul_pow,prod_mul_distrib,weight,Finset.prod_pow_eq_pow_sum]

theorem solves {k n D : ℕ} {w : Coefs} (hw : Grid.Moments D w)
    (rhs : ℕ → Term) (degree : ∀ i < n, FiniteDrawing.FiniteZero.Degree D
      (fun z : Fin (k+n) → ℝ => (rhs i).eval (Formula.extend z))) (T x : ℕ → ℝ)
    (root : ∀ i < n, x i ^ (D+1) = (rhs i).eval (concat k n T x)) :
    Solves k n D ((D+1)^(k+n)) (param k n D) (spatial k n D) (coefficients k n D w rhs)
      T (fun i => (mult k n D w : ℝ) * x i) := by
  intro i hi
  rw [mul_pow,root i hi,pow_succ,mul_assoc,recover hw rhs i (degree i hi),mul_sum]
  apply sum_congr rfl
  intro v _
  rw [coefficients,Int.cast_mul,Int.cast_pow,mon_scale]
  have combine : (mult k n D w : ℝ) ^ D =
      (mult k n D w : ℝ) ^ (D - weight n (spatial k n D i v)) *
      (mult k n D w : ℝ) ^ weight n (spatial k n D i v) := by
    rw [← pow_add,Nat.sub_add_cancel (spatial_le k n D i v)]
  rw [combine]
  ring

end Interp
end
#print axioms Interp.degree
#print axioms Interp.solves
end Bridge.Workspace.Param
