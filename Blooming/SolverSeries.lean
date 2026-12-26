import SolverDegree
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

namespace Bridge.Workspace.Walk

structure Series where
  coeff : ℕ → ℤ

@[ext] theorem Series.ext {x y : Series} (h : ∀ n, x.coeff n = y.coeff n) : x = y := by
  cases x
  cases y
  exact congrArg Series.mk (funext h)

instance : Zero Series := ⟨⟨fun _ => 0⟩⟩
instance : One Series := ⟨⟨fun n => if n = 0 then 1 else 0⟩⟩
instance : Add Series := ⟨fun x y => ⟨fun n => x.coeff n + y.coeff n⟩⟩
instance : Neg Series := ⟨fun x => ⟨fun n => -x.coeff n⟩⟩
instance : Sub Series := ⟨fun x y => ⟨fun n => x.coeff n - y.coeff n⟩⟩
instance : Mul Series := ⟨fun x y => ⟨fun n =>
  ∑ i ∈ Finset.range (n+1), x.coeff i * y.coeff (n-i)⟩⟩

@[simp] theorem coeff_zero (n : ℕ) : (0:Series).coeff n = 0 := rfl
@[simp] theorem coeff_one (n : ℕ) : (1:Series).coeff n = if n = 0 then 1 else 0 := rfl
@[simp] theorem coeff_add (x y : Series) (n : ℕ) :
    (x+y).coeff n = x.coeff n + y.coeff n := rfl
@[simp] theorem coeff_neg (x : Series) (n : ℕ) : (-x).coeff n = -x.coeff n := rfl
@[simp] theorem coeff_sub (x y : Series) (n : ℕ) :
    (x-y).coeff n = x.coeff n - y.coeff n := rfl

theorem coeff_mul (x y : Series) (n : ℕ) :
    (x*y).coeff n = ∑ i ∈ Finset.range (n+1), x.coeff i * y.coeff (n-i) := rfl

private theorem convolution_comm (x y : Series) : x * y = y * x := by
  ext n
  rw [coeff_mul,coeff_mul,← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  rw [show n+1-1-i = n-i by omega, show n-(n-i) = i by omega, Int.mul_comm]

private theorem convolution_assoc (x y z : Series) : x * y * z = x * (y * z) := by
  ext n
  simp only [coeff_mul,Finset.sum_mul,Finset.mul_sum,Int.mul_assoc]
  let f (i j : ℕ) := x.coeff i * (y.coeff j * z.coeff (n-i-j))
  refine Eq.trans ?_ ((Finset.sum_range_diag_flip (n+1) f).trans ?_)
  · apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro k hk
    have := Finset.mem_range.mp hk
    unfold f
    rw [show n-k-(m-k) = n-m by omega]
  · apply Finset.sum_congr rfl
    intro m hm
    have := Finset.mem_range.mp hm
    rw [show n+1-m = n-m+1 by omega]

private theorem convolution_one (x : Series) : 1 * x = x := by
  ext n
  simp [coeff_mul,ite_mul]

instance : CommRing Series where
  add_assoc := by intros; ext n; simp only [coeff_add,Int.add_assoc]
  add_comm := by intros; ext n; simp only [coeff_add,Int.add_comm]
  zero_add := by intros; ext n; simp
  add_zero := by intros; ext n; simp
  neg_add_cancel := by intros; ext n; simp
  sub_eq_add_neg := by intros; ext n; simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc := convolution_assoc
  mul_comm := convolution_comm
  one_mul := convolution_one
  mul_one := fun x => (convolution_comm x 1).trans (convolution_one x)
  zero_mul := by intros; ext n; simp [coeff_mul]
  mul_zero := by intros; ext n; simp [coeff_mul]
  left_distrib := by intros; ext n; simp [coeff_mul,Int.mul_add,Finset.sum_add_distrib]
  right_distrib := by intros; ext n; simp [coeff_mul,Int.add_mul,Finset.sum_add_distrib]

@[simp] theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → Series) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi,ih]

def step (a : ℤ) : Series := ⟨fun n => if n = 1 then a else 0⟩

theorem coeff_step (a : ℤ) (n : ℕ) : (step a).coeff n = if n = 1 then a else 0 := rfl

@[simp] theorem coeff_step_zero (a : ℤ) : (step a).coeff 0 = 0 := rfl

@[simp] theorem coeff_step_mul_zero (a : ℤ) (f : Series) :
    (step a * f).coeff 0 = 0 := by simp [coeff_mul]

@[simp] theorem coeff_step_mul_succ (a : ℤ) (f : Series) (n : ℕ) :
    (step a * f).coeff (n+1) = a * f.coeff n := by
  simp [coeff_mul,coeff_step,ite_mul]

example (x y : Series) : (x+y)^2 = x*x + 2*x*y + y*y := by ring

#print axioms coeff_step_mul_succ
#print axioms coeff_sum
end Bridge.Workspace.Walk
