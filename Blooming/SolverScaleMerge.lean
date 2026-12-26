import SolverParam
import SolverTensor

namespace Bridge.Workspace.ScaleMerge
open Rewrite Finset
noncomputable section

def length (D B E R : ℕ) := (D+1)*(B+1) + R*(E+1)

def parameter (n B E : ℕ) : Powers := fun i u _ =>
  if i < n then u % (B+1) else u % (E+1)

def spatial (n D B E R : ℕ) (e : ℕ → ℕ → ℕ) : Powers := fun i u j =>
  if i < n then
    if u < (D+1)*(B+1) then unit i (u/(B+1)) j else 0
  else
    if u < R*(E+1) then (if j < n then e (u/(E+1)) j else 0) else 0

def coefficients {n : ℕ} (D B E R : ℕ) (g : Fin n → Polar.Table) (q : Polar.Table) :
    Coefs := fun i u =>
  if h : i < n then
    if u < (D+1)*(B+1) then g ⟨i,h⟩ (u/(B+1)) (u%(B+1)) else 0
  else
    if u < R*(E+1) then q (u/(E+1)) (u%(E+1)) else 0

variable {n D B E R : ℕ} {g : Fin n → Polar.Table} {q : Polar.Table} {e : ℕ → ℕ → ℕ}

theorem tail_weight (n : ℕ) (v : ℕ → ℕ) :
    weight (n+1) (fun j => if j < n then v j else 0) = weight n v := by
  rw [weight,sum_range_succ,ite_eq_right (lt_irrefl _),add_zero]
  exact sum_congr rfl fun _ hj => ite_eq_left (mem_range.mp hj)

theorem tail_mon (n : ℕ) (v : ℕ → ℕ) (y : ℕ → ℝ) :
    Polar.mon (n+1) y (fun j => if j < n then v j else 0) = Polar.mon n y v := by
  rw [Polar.mon,prod_range_succ,ite_eq_right (lt_irrefl _),pow_zero,mul_one]
  exact prod_congr rfl fun _ hj => by rw [ite_eq_left (mem_range.mp hj)]

theorem degree (B E : ℕ) (he : ∀ l < R, weight n (e l) ≤ D) :
    Param.Degree 1 (n+1) D (B+E) (length D B E R) (parameter n B E)
      (spatial n D B E R e) := by
  intro i hi u _
  constructor
  · by_cases a : i < n
    · by_cases b : u < (D+1)*(B+1)
      · have lt := (Nat.div_lt_iff_lt_mul (Nat.succ_pos B)).mpr b
        simpa [spatial,a,b,weight,unit,hi] using Nat.le_of_lt_succ lt
      · simp [spatial,a,b,weight]
    · by_cases b : u < R*(E+1)
      · unfold spatial
        simp only [ite_eq_right a,ite_eq_left b,tail_weight]
        exact he _ ((Nat.div_lt_iff_lt_mul (Nat.succ_pos E)).mpr b)
      · simp [spatial,a,b,weight]
  · intro j _
    unfold parameter
    split
    · exact (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))).trans (Nat.le_add_right _ _)
    · exact (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))).trans (Nat.le_add_left _ _)

theorem rectangular {r m L : ℕ} (le : r*(m+1) ≤ L) (f : ℕ → ℝ) (a : ℕ → ℕ → ℝ)
    (inside : ∀ u < r*(m+1), f u = a (u/(m+1)) (u%(m+1)))
    (outside : ∀ u, ¬ u < r*(m+1) → f u = 0) :
    (∑ u ∈ range L, f u) = ∑ b ∈ range r, ∑ j ∈ range (m+1), a b j := by
  refine Eq.trans (sum_subset (range_mono le)
    (fun u _ hu => outside u (mt mem_range.mpr hu))).symm ?_
  rw [Grid.sum_blocks]
  refine sum_congr rfl fun b hb => sum_congr rfl fun j hj => ?_
  have lt := mem_range.mp hj
  have ok : b*(m+1)+j < r*(m+1) := by
    have bd := Nat.mul_le_mul_right (m+1) (mem_range.mp hb)
    rw [Nat.succ_mul] at bd
    omega
  rw [inside _ ok,Nat.add_comm (b*(m+1)),Nat.add_mul_div_right _ _ (Nat.succ_pos _),
    Nat.div_eq_of_lt lt,zero_add,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt lt]

theorem solves {T y : ℕ → ℝ} {t : ℝ} (ht : T 0 = t)
    (axis : ∀ i : Fin n, y i.val ^ (D+1) =
      ∑ b ∈ range (D+1), ∑ j ∈ range (B+1), (g i b j : ℝ) * t ^ j * y i.val ^ b)
    (test : y n ^ (D+1) =
      ∑ l ∈ range R, ∑ j ∈ range (E+1), (q l j : ℝ) * t ^ j * Polar.mon n y (e l)) :
    Param.Solves 1 (n+1) D (length D B E R) (parameter n B E) (spatial n D B E R e)
      (coefficients D B E R g q) T y := by
  intro i hi
  by_cases h : i < n
  · rw [axis ⟨i,h⟩]
    symm
    apply rectangular (Nat.le_add_right _ _)
    · intro u hu
      simp [parameter,coefficients,spatial,h,hu,Polar.mon,ht,unit,hi,mul_assoc]
    · intro u hu
      simp [coefficients,h,hu]
  · have eq : i = n := by omega
    subst i
    rw [test]
    symm
    apply rectangular (Nat.le_add_left _ _)
    · intro u hu
      unfold spatial
      simp only [ite_eq_right h,ite_eq_left hu,tail_mon]
      have pm : Polar.mon 1 T (parameter n B E n u) = t ^ (u%(E+1)) := by
        simp [Polar.mon,parameter,ht]
      simp [pm,coefficients,hu,mul_assoc]
    · intro u hu
      simp [coefficients,hu]

end
#print axioms degree
#print axioms solves
end Bridge.Workspace.ScaleMerge
