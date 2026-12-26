import SolverTriangularPlain
import SolverTriangularSymbolic

namespace Bridge.Workspace.Triangular.Symbolic
open Rewrite Finset FiniteDrawing.FiniteZero
noncomputable section

def measurements (k n B D N L m i r M : ℕ) (p e : Powers) (c : Coefs)
    (A : ℤ) (j u : ℕ) : ℤ :=
  Walk.characteristic r (intMat k n B D N L m i p e c (digits M u)) (2^r-j) * A^j

def data (k n B D N L m i r M : ℕ) (p e : Powers) (c : Coefs)
    (A : ℤ) (w : Coefs) (u j : ℕ) : ℤ :=
  Grid.extract k M w (measurements k n B D N L m i r M p e c A) j u

variable {k n B D N E L m i r M : ℕ} {p e : Powers} {w c : Coefs}
    {A : ℤ} {T x : ℕ → ℝ}

theorem data_row (hw : Grid.Moments M w) (cap : 2^r * (k*B) ≤ M)
    (n D N L m i : ℕ) (p e : Powers) (c : Coefs) (A : ℤ) (T : ℕ → ℝ) (j : ℕ) :
    Polar.row k M (data k n B D N L m i r M p e c A w) T j =
      (Grid.scale M w : ℝ)^k *
        (char r (matrix k n B D N L m i p e c T) (2^r-j) * (A : ℝ)^j) := by
  let f (v : Fin k → ℝ) := char r (matFn k n B D N L m i p e c v) (2^r-j) * (A : ℝ)^j
  have hf : Degree M f := by
    have deg := (mat_deg k n B D N L m i p e c).char_deg r (2^r-j)
    exact (deg.mul (Degree.const ((A : ℝ)^j))).raise
      ((Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans cap)
  have grid (u : ℕ) : f (Grid.point (Fin.val (n:=k)) M u) =
      (measurements k n B D N L m i r M p e c A j u : ℝ) := by
    change char r (matFn k n B D N L m i p e c (points (fun j => digits M u j.val))) _ *
      (A : ℝ)^j = _
    rw [mat_cast,char_cast,measurements,Int.cast_mul,Int.cast_pow]
  have recov := plain_eval hf hw T
  simp only [plain,grid] at recov
  unfold f at recov
  rw [mat_restrict] at recov
  simpa only [Polar.row,data,Grid.extract,Int.cast_sum,Int.cast_mul] using recov

theorem data_live (hw : Grid.Moments M w) (cap : 2^r * (k*B) ≤ M)
    (n D N L m i : ℕ) (p e : Powers) (c : Coefs) (nz : A ≠ 0) (T : ℕ → ℝ) :
    Polar.row k M (data k n B D N L m i r M p e c A w) T (2^r) ≠ 0 := by
  rw [data_row hw cap,Nat.sub_self,char_zero,one_mul]
  exact mul_ne_zero (pow_ne_zero _ (Grid.scale_real_pos hw).ne')
    (pow_ne_zero _ (Int.cast_ne_zero.mpr nz))

theorem data_law (hw : Grid.Moments M w) (cap : 2^r * (k*B) ≤ M)
    (hi : i < n) (le : D+1 ≤ N) (bound : n*D+1 ≤ N)
    (fit : N*E ≤ B) (size : Param.rows k n B N ≤ 2^m) (pad : (D+1)^n ≤ 2^r)
    (deg : Param.Degree k n D E L p e) (sol : Param.Solves k n D L p e c T x)
    {y : ℝ} (eq : x i = (A : ℝ) * y) :
    Polar.H k M (2^r) (data k n B D N L m i r M p e c A w) 0 T y = 0 := by
  have vanish := law hi le bound fit size pad deg sol
  rw [eq] at vanish
  change Thom.value (2^r) (Polar.row k M (data k n B D N L m i r M p e c A w) T) y = 0
  rw [Thom.value,← sum_range_reflect]
  refine Eq.trans ?_ ((congrArg ((Grid.scale M w : ℝ)^k * ·) vanish).trans (mul_zero _))
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [Nat.add_sub_cancel,data_row hw cap,Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp hj)),
    mul_pow]
  ring

#print axioms data_live
#print axioms data_law
end
end Bridge.Workspace.Triangular.Symbolic
