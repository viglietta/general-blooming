import SolverTriangularRoots
import SolverInterpolate

namespace Bridge.Workspace.Triangular.Fixed
open Finset Rewrite FiniteDrawing.FiniteZero
noncomputable section

abbrev Laws (k : ℕ) := ℕ → (Fin k → ℝ) → ℝ

def atStep (k : ℕ) (z : ℕ → ℝ) (i : ℕ) (t : ℝ) (j : Fin k) :=
  if j.val < i then z j.val else if j.val = i then t else 1

def Tested (k H : ℕ) (F : Laws k) (A : Coefs) : Prop :=
  ∀ i < k, Degree H (F i) ∧ ∀ u < (H+1)^k,
    F i (Grid.point (Fin.val (n:=k)) H u) = (A i u : ℝ)

def LocalRoot (k : ℕ) (F : Laws k) (z : ℕ → ℝ) : Prop :=
  ∀ i < k, (∃ t, F i (atStep k z i t) ≠ 0) ∧ F i (atStep k z i (z i)) = 0

theorem exp_le (k H t j : ℕ) : Grid.exponent k H t j ≤ H := by
  unfold Grid.exponent
  split
  · exact Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
  · exact Nat.zero_le _

variable {k H : ℕ} {F : Laws k} {A w : Coefs} {z : ℕ → ℝ}

private def extend (v : Fin k → ℝ) (j : ℕ) := if h : j < k then v ⟨j,h⟩ else 0

private theorem restrict_mon (z : ℕ → ℝ) {i : ℕ} (hi : i < k) (t : ℝ) (p : ℕ → ℕ) :
    (∏ j ∈ range k, extend (atStep k z i t) j ^ p j) = mon i z p * t ^ p i := by
  have e : (∏ j ∈ range (i+1), extend (atStep k z i t) j ^ p j) =
      ∏ j ∈ range k, extend (atStep k z i t) j ^ p j := by
    apply prod_subset (range_mono hi)
    intro j hj out
    have gt : i < j := by simp at out; omega
    simp [extend,atStep,mem_range.mp hj,gt.not_gt,gt.ne']
  rw [← e,prod_range_succ]
  have jth : extend (atStep k z i t) i = t := by simp [extend,atStep,hi]
  rw [jth]
  apply congrArg (· * t ^ p i)
  exact prod_congr rfl fun j hj => by
    have lt := mem_range.mp hj
    simp [extend,atStep,lt,lt.trans hi]

theorem Tested.recover (h : Tested k H F A) (hw : Grid.Moments H w)
    (z : ℕ → ℝ) {i : ℕ} (hi : i < k) (t : ℝ) :
    Thom.value H (coeff ((H+1)^k) (fun _ => Grid.exponent k H) (Grid.extract k H w A) z i) t =
      (Grid.scale H w : ℝ)^k * F i (atStep k z i t) := by
  have eq := Grid.interpolation extend (Fin.val (n:=k)) (fun j => j.isLt)
    (fun v j => by simp [extend]) (fun j hj => ⟨⟨j,hj⟩,rfl⟩)
    (h i hi).1 w hw (atStep k z i t)
  rw [← eq,Grid.interpolate,Thom.value]
  simp only [coeff,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  have lt := Nat.lt_succ_of_le (exp_le k H r i)
  rw [sum_eq_single_of_mem _ (mem_range.mpr lt)]
  · rw [ite_eq_left rfl,restrict_mon _ hi,mul_assoc,← sum_mul]
    apply congrArg (· * (mon i z (Grid.exponent k H r) * t ^ Grid.exponent k H r i))
    rw [Grid.extract,Int.cast_sum]
    exact sum_congr rfl fun u hu => by rw [Int.cast_mul,(h i hi).2 u (mem_range.mp hu)]
  · intro j _ ne
    simp [Ne.symm ne]

theorem Tested.root (h : Tested k H F A) (hw : Grid.Moments H w)
    (hz : LocalRoot k F z) :
    Root k H ((H+1)^k) (fun _ => Grid.exponent k H) (Grid.extract k H w A) z := by
  constructor
  · intro i hi
    obtain ⟨a,ha⟩ := (hz i hi).1
    by_contra! bad
    apply mul_ne_zero (pow_ne_zero k (Grid.scale_real_pos hw).ne') ha
    rw [← h.recover hw z hi a,Thom.value]
    exact sum_eq_zero fun j hj => by rw [bad _ (Nat.le_of_lt_succ (mem_range.mp hj)),zero_mul]
  · intro i hi
    rw [h.recover hw z hi,(hz i hi).2,mul_zero]

#print axioms Tested.root
end
end Bridge.Workspace.Triangular.Fixed
