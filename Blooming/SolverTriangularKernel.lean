import SolverTriangularWalk
import SolverInterpolate
import SolverPolarGrid

namespace Bridge.Workspace.Triangular
open FiniteDrawing.FiniteZero Finset
noncomputable section

variable {k D m : ℕ}

def points (t : Fin k → ℕ) : Fin k → ℝ := fun i => t i

theorem on_grid {f : (Fin k → ℝ) → ℝ} (hf : Degree D f)
    (h : ∀ t : Fin k → ℕ, f (points t) = 0) (z : Fin k → ℝ) : f z = 0 := by
  let v (x : Fin k → ℝ) (j : ℕ) := if u : j < k then x ⟨j,u⟩ else 0
  obtain ⟨w,hw⟩ := Polar.moment_exists D
  have e := Grid.interpolation v (Fin.val (n:=k)) (fun i => i.isLt)
    (fun x i => by simp [v]) (fun j hj => ⟨⟨j,hj⟩,rfl⟩) hf w hw z
  apply (mul_eq_zero.mp _).resolve_left (pow_ne_zero k (Grid.scale_real_pos hw).ne')
  have zero (u) : f (Grid.point (Fin.val (n:=k)) D u) = 0 :=
    h (fun i => Rewrite.digits D u i.val)
  rw [← e]
  simp [Grid.interpolate,zero]

def Integral (A : (Fin k → ℝ) → Mat) :=
  ∀ t : Fin k → ℕ, ∃ B : ℕ → ℕ → ℤ, A (points t) = castMat B

theorem MatrixDegree.annihilate {A : (Fin k → ℝ) → Mat} (ha : MatrixDegree D A)
    (int : Integral A) (z : Fin k → ℝ) {i j : ℕ} (hi : i < 2^m) (hj : j < 2^m) :
    ∑ l ∈ range (2^m+1), char m (A z) l * power m (A z) (2^m-l) i j = 0 := by
  let F (l) (t : Fin k → ℝ) := char m (A t) l * power m (A t) (2^m-l) i j
  have deg : Degree (2^m*D) (fun t => ∑ l ∈ range (2^m+1), F l t) := by
    apply sum_deg F
    intro l hl
    have e := (ha.char_deg m l).mul (ha.power_deg m (2^m-l) i j)
    rw [← Nat.add_mul,Nat.add_sub_of_le (Nat.le_of_lt_succ hl)] at e
    exact e
  apply on_grid deg _ z
  intro t
  obtain ⟨B,b⟩ := int t
  have e := congrArg (fun a : ℤ => (a : ℝ)) (Walk.annihilate B i j m hi hj)
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_zero] at e
  simpa only [F,b,char_cast,power_cast] using e

def Eigen (m : ℕ) (A : Mat) (r : ℝ) (v : ℕ → ℝ) :=
  ∀ i < 2^m, (∑ j ∈ range (2^m), A i j * v j) = r * v i

theorem Eigen.power_eval {A : Mat} {r : ℝ} {v : ℕ → ℝ} (e : Eigen m A r v)
    (n i : ℕ) (hi : i < 2^m) :
    ∑ j ∈ range (2^m), power m A n i j * v j = r^n * v i := by
  induction n with
  | zero => simp [power,ite_mul,hi]
  | succ n ih =>
    simp only [power,sum_mul,mul_assoc]
    rw [sum_comm]
    calc
      _ = ∑ t ∈ range (2^m), r * (power m A n i t * v t) := by
        refine sum_congr rfl fun t ht => ?_
        rw [← mul_sum,e t (mem_range.mp ht)]
        ring
      _ = _ := by rw [← mul_sum,ih,pow_succ]; ring

theorem MatrixDegree.eigen_law {A : (Fin k → ℝ) → Mat} (ha : MatrixDegree D A)
    (int : Integral A) (z : Fin k → ℝ) {r : ℝ} {v : ℕ → ℝ}
    (e : Eigen m (A z) r v) (unit : v 0 = 1) :
    ∑ l ∈ range (2^m+1), char m (A z) l * r^(2^m-l) = 0 := by
  have pos := Nat.two_pow_pos m
  have at0 (l : ℕ) : r^l = ∑ j ∈ range (2^m), power m (A z) l 0 j * v j := by
    rw [e.power_eval l 0 pos,unit,mul_one]
  simp_rw [at0,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro j hj
  simp only [← mul_assoc,← sum_mul,ha.annihilate int z pos (mem_range.mp hj),zero_mul]

#print axioms MatrixDegree.annihilate
#print axioms MatrixDegree.eigen_law
end
end Bridge.Workspace.Triangular
