import SolverShellShiftMinimum
import SolverDouble

noncomputable section
namespace FiniteDrawing.FiniteZero.Minimum
open Set
open scoped Classical
set_option maxHeartbeats 650000

variable {ι : Type} {d m H : ℕ} {F : (ι → ℝ) → ℝ}

def pack (x : ι → ℝ) (v : ℝ) : Option ι → ℝ
  | none => v
  | some i => x i

def objective (F : (ι → ℝ) → ℝ) (y : Option ι → ℝ) :=
  F (y ∘ some) + (y none - F (y ∘ some))^2

theorem objective_cost (h : IDegree d (2^m) F) :
    IDegree (2*(d+1)) (2^(2*(m+1)+1)) (objective F) := by
  have f := (h.rename some).raise (by omega : d ≤ d+1) le_rfl
  have x : IDegree (d+1) (2^m) (fun y : Option ι → ℝ => y none) :=
    (IDegree.coord _).raise (by omega) Nat.one_le_two_pow
  have v : IDegree (d+1) (2^(m+1)) (fun y => y none - F (y ∘ some)) := by
    simp only [sub_eq_add_neg]
    exact (x.add (neg f)).raise le_rfl (by rw [pow_succ,mul_two])
  have t := (v.mul v).raise (by omega : d+1+(d+1) ≤ 2*(d+1))
    (le_of_eq (show 2^(m+1)*2^(m+1) = 2^(2*(m+1)) by rw [two_mul (m+1),← pow_add]))
  have w := h.rename some
  have u := w.raise (by omega : d ≤ 2*(d+1))
    (Nat.pow_le_pow_right (by decide) (by omega : m ≤ 2*(m+1)))
  unfold objective
  simp only [sq]
  exact (u.add t).raise le_rfl (by rw [pow_succ,mul_two])

variable [Fintype ι]

def value_bits (n d m : ℕ) := bits (n+1) (2*(d+1)) (2*(m+1)+1)

theorem minimum_value (h : IDegree d (2^m) F) {x : ι → ℝ} (least : ∀ z, F x ≤ F z)
    (pos : 0 < F x) : 1/(2:ℝ)^value_bits (Fintype.card ι) d m ≤ F x := by
  let z := pack x (F x)
  have eq : objective F z = F x := by
    change F x + (F x - F x)^2 = F x
    ring
  have lo (y : Option ι → ℝ) : objective F z ≤ objective F y := by
    rw [eq,objective]
    exact (least _).trans (le_add_of_nonneg_right (sq_nonneg _))
  have val (y : Option ι → ℝ) (hy : objective F y = objective F z) : y none = F x := by
    rw [eq,objective] at hy
    have a : (y none - F (y ∘ some))^2 = 0 :=
      le_antisymm (by linarith only [least (y ∘ some),hy]) (sq_nonneg _)
    rw [a,add_zero] at hy
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp a)).trans hy
  obtain ⟨y,e,l⟩ := min_coordinate (objective_cost h) lo none
    (fun t ht => pos.trans_eq (val t ht).symm)
  rw [val y e,Fintype.card_option] at l
  exact l

theorem radial_cost : IDegree (ι:=ι) 2 (Fintype.card ι) (penalty 0) := by
  have aux (s : Finset ι) : IDegree 2 s.card (fun x : ι → ℝ => ∑ i ∈ s, x i ^ 2) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.card_empty,Finset.sum_empty]
      exact zero.raise (by decide) le_rfl
    | @insert j s hj ih =>
      simp only [Finset.card_insert_of_notMem hj,Finset.sum_insert hj,sq] at *
      exact (((IDegree.coord j).mul (IDegree.coord j)).add ih).raise le_rfl (by omega)
  have e := aux Finset.univ
  rw [Finset.card_univ] at e
  change IDegree 2 (Fintype.card ι) (fun x : ι → ℝ => ∑ i, x i ^ 2)
  exact e

def restrict (F : (ι → ℝ) → ℝ) (b : ℕ) (y : Option ι → ℝ) :=
  F (y ∘ some) + (penalty 0 y - (2:ℝ)^b)^2

theorem restrict_cost (h : IDegree d (2^m) F) (b : ℕ) :
    IDegree (d+4) (2^(m+2*(Fintype.card ι+1+b+1)+1)) (restrict F b) := by
  let k := Fintype.card ι+1+b
  have w : IDegree (ι:=Option ι) 0 (2^b) (fun _ => (2:ℝ)^b) := by
    simpa using (IDegree.const (ι:=Option ι) ((2:ℤ)^b))
  have p : IDegree (ι:=Option ι) 2 (2^k) (penalty 0) := by
    apply radial_cost.raise le_rfl
    rw [Fintype.card_option]
    exact (Nat.le_add_right _ b).trans Nat.lt_two_pow_self.le
  have c := (neg w).raise (by decide : 0 ≤ 2) (Nat.pow_le_pow_right
    (by decide) (by unfold k; omega : b ≤ k))
  have u : IDegree (ι:=Option ι) 2 (2^(k+1)) (fun y => penalty 0 y - (2:ℝ)^b) := by
    simp only [sub_eq_add_neg]
    exact (p.add c).raise le_rfl (by rw [pow_succ,mul_two])
  have t := (u.mul u).raise (by omega : 2+2 ≤ d+4)
    (le_of_eq (show 2^(k+1)*2^(k+1) = 2^(2*(k+1)) by rw [two_mul (k+1),← pow_add]))
  have w := (h.rename some).raise (by omega : d ≤ d+4) le_rfl
  unfold restrict
  simp only [sq]
  apply (w.add t).raise le_rfl
  rw [pow_succ,mul_two]
  exact Nat.add_le_add (Nat.pow_le_pow_right (by decide) (by omega))
    (Nat.pow_le_pow_right (by decide) (by unfold k; omega))

def box_bits (n d m b : ℕ) := value_bits (n+1) (d+4) (m+2*(n+1+b+1)+1)

theorem box_lower (h : IDegree d (2^m) F) (nn : ∀ z, 0 ≤ F z) (b : ℕ)
    (positive : ∀ z, penalty 0 z ≤ (2:ℝ)^b → 0 < F z)
    (x : ι → ℝ) (p : penalty 0 x ≤ (2:ℝ)^b) :
    1/(2:ℝ)^box_bits (Fintype.card ι) d m b ≤ F x := by
  let v := pack x (Real.sqrt ((2:ℝ)^b - penalty 0 x))
  have eq : restrict F b v = F x := by
    have t : penalty 0 v = (2:ℝ)^b := by
      unfold penalty
      rw [Fintype.sum_option]
      simp only [v,pack,Real.sq_sqrt (sub_nonneg.mpr p)]
      simp only [penalty,Nat.mul_zero,Nat.zero_add]
      ring
    rw [restrict,t,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero]
    rfl
  have low (z : Option ι → ℝ) : 0 < restrict F b z := by
    unfold restrict
    by_cases w : penalty 0 z = (2:ℝ)^b
    · have u : penalty 0 (z ∘ some) ≤ penalty 0 z := by
        unfold penalty
        rw [Fintype.sum_option]
        simp only [Function.comp_apply,Nat.mul_zero,Nat.zero_add]
        linarith only [sq_nonneg (z none)]
      exact add_pos_of_pos_of_nonneg (positive _ (u.trans_eq w)) (sq_nonneg _)
    exact add_pos_of_nonneg_of_pos (nn _) (sq_pos_of_ne_zero (sub_ne_zero.mpr w))
  let L := (2:ℝ)^b + F x + 1
  have bound (z : Option ι → ℝ) (le : restrict F b z ≤ F x) : penalty 0 z ≤ L := by
    unfold restrict at le
    unfold L
    linarith only [le,nn (z ∘ some),sq_nonneg (penalty 0 z - (2:ℝ)^b - 1/2)]
  have c := restrict_cost h b
  obtain ⟨y,_,min⟩ := (penalty_compact 0 L).exists_isMinOn ⟨v,bound v eq.le⟩
    c.real.continuous.continuousOn
  have l : restrict F b y ≤ F x := (min (bound v eq.le)).trans_eq eq
  have least (z : Option ι → ℝ) : restrict F b y ≤ restrict F b z := by
    rcases le_total (restrict F b z) (F x) with a|a
    · exact min (bound z a)
    exact l.trans a
  have e := (minimum_value c least (low y)).trans l
  rw [Fintype.card_option] at e
  exact e

#print axioms minimum_value
#print axioms box_lower
end FiniteDrawing.FiniteZero.Minimum
