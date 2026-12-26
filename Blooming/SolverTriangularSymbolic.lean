import SolverTriangularEigen
import SolverTriangularScale

namespace Bridge.Workspace.Triangular.Symbolic
open Rewrite Finset FiniteDrawing.FiniteZero
noncomputable section

variable {k n B D N E L m i r : ℕ} {p e : Powers} {c : Coefs} {T x : ℕ → ℝ}

def extend (z : Fin k → ℝ) (j : ℕ) := if h : j < k then z ⟨j,h⟩ else 0

theorem digit_degree (k B u : ℕ) : Degree (k*B)
    (fun z : Fin k → ℝ => Polar.mon k (extend z) (digits B u)) := by
  have dir (j : ℕ) : Degree 1 (fun z : Fin k → ℝ => extend z j) := by
    by_cases h : j < k
    · simp only [extend,dite_eq_left h]
      exact .coord _
    · simp only [extend,dite_eq_right h]
      exact (Degree.const _).raise (Nat.zero_le _)
  have h (a : ℕ) : Degree (a*B)
      (fun z : Fin k → ℝ => ∏ j ∈ range a, extend z j ^ digits B u j) := by
    induction a with
    | zero =>
      simp only [range_zero,prod_empty,Nat.zero_mul]
      exact .const _
    | succ a ih =>
      have le : digits B u a ≤ B := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos B))
      simp only [prod_range_succ,Nat.succ_mul]
      exact ih.mul ((pow_deg (dir a) _).raise (by rw [Nat.mul_one]; exact le))
  exact h k

def matFn (k n B D N L m i : ℕ) (p e : Powers) (c : Coefs) (z : Fin k → ℝ) :=
  matrix k n B D N L m i p e c (extend z)

def intMat (k n B D N L m i : ℕ) (p e : Powers) (c : Coefs) (z : ℕ → ℕ) (u v : ℕ) : ℤ :=
  if u < (D+1)^n then
    ∑ a ∈ range ((B+1)^k), raw k n B D N L m i p e c u v a *
      ∏ j ∈ range k, (z j : ℤ) ^ digits B a j
  else 0

theorem mat_deg (k n B D N L m i : ℕ) (p e : Powers) (c : Coefs) :
    MatrixDegree (k*B) (matFn k n B D N L m i p e c) := by
  intro u v
  by_cases h : u < (D+1)^n
  · simp only [matFn,matrix,h,↓reduceIte]
    apply Box.sum (fun a z => (raw k n B D N L m i p e c u v a : ℝ) *
      Polar.mon k (extend z) (digits B a)) _ (range ((B+1)^k))
    intro a
    simpa only [Nat.zero_add] using
      (Degree.const (raw k n B D N L m i p e c u v a : ℝ)).mul (digit_degree k B a)
  · simp only [matFn,matrix,h,↓reduceIte]
    exact (Degree.const _).raise (Nat.zero_le _)

theorem mat_cast (k n B D N L m i : ℕ) (p e : Powers) (c : Coefs) (z : ℕ → ℕ) :
    matFn k n B D N L m i p e c (points (fun j => z j.val)) =
      castMat (intMat k n B D N L m i p e c z) := by
  funext u v
  by_cases h : u < (D+1)^n
  · simp only [matFn,matrix,castMat,intMat,h,↓reduceIte,Int.cast_sum,Int.cast_mul,
      Int.cast_prod,Int.cast_pow,Int.cast_natCast]
    refine sum_congr rfl fun a _ => congrArg (_ * ·) ?_
    exact prod_congr rfl fun j hj => by simp [extend,points,mem_range.mp hj]
  · simp [matFn,matrix,castMat,intMat,h]

theorem mat_int (k n B D N L m i : ℕ) (p e : Powers) (c : Coefs) :
    Integral (matFn k n B D N L m i p e c) := by
  intro z
  let v (j : ℕ) := if h : j < k then z ⟨j,h⟩ else 0
  have eq : (fun j : Fin k => v j.val) = z := by funext j; simp [v]
  exact ⟨intMat k n B D N L m i p e c v,by simpa only [eq] using mat_cast k n B D N L m i p e c v⟩

theorem mat_restrict (k n B D N L m i : ℕ) (p e : Powers) (c : Coefs) (T : ℕ → ℝ) :
    matFn k n B D N L m i p e c (fun j => T j.val) =
      matrix k n B D N L m i p e c T := by
  have eq (a : ℕ) : Polar.mon k (extend (fun j : Fin k => T j.val)) (digits B a) =
      Polar.mon k T (digits B a) := by
    exact prod_congr rfl fun j hj => by simp [extend,mem_range.mp hj]
  funext u v
  simp only [matFn,matrix,eq]

theorem law (hi : i < n) (le : D+1 ≤ N) (bound : n*D+1 ≤ N)
    (fit : N*E ≤ B) (size : Param.rows k n B N ≤ 2^m) (pad : (D+1)^n ≤ 2^r)
    (deg : Param.Degree k n D E L p e) (sol : Param.Solves k n D L p e c T x) :
    ∑ j ∈ range (2^r+1), char r (matrix k n B D N L m i p e c T) j * x i ^ (2^r-j) = 0 := by
  have evt := eigen hi le bound fit size pad deg sol
  rw [← mat_restrict] at evt ⊢
  exact (mat_deg _ _ _ _ _ _ _ _ _ _ _).eigen_law (mat_int _ _ _ _ _ _ _ _ _ _ _) _
    evt (vector_unit n D x)

#print axioms law
end
end Bridge.Workspace.Triangular.Symbolic
