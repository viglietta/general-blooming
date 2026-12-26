import SolverDegree
import Mathlib.Topology.MetricSpace.ProperSpace

namespace FiniteDrawing.FiniteZero
variable {ι : Type} {d : ℕ} {P : (ι → ℝ) → ℝ}

theorem Degree.continuous (hp : Degree d P) : Continuous P := by
  induction hp with
  | const => exact continuous_const
  | coord i => exact continuous_apply i
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | raise _ _ ih => exact ih

namespace Box

theorem rename {κ : Type} (u : ι → κ) (hp : Degree d P) :
    Degree d (fun x : κ → ℝ => P (fun i => x (u i))) := by
  induction hp with
  | const => exact .const _
  | coord i => exact .coord (u i)
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | raise _ e ih => exact ih.raise e

theorem square (hp : Degree d P) : Degree (d+d) (fun x => P x ^ 2) := by
  simp only [sq]
  exact hp.mul hp

theorem shift (hp : Degree d P) (b : ℝ) : Degree d (fun x => P x - b) := by
  simp only [sub_eq_add_neg]
  exact hp.add ((Degree.const (-b)).raise (Nat.zero_le _))

theorem sum {κ : Type} (f : κ → (ι → ℝ) → ℝ) (h : ∀ i, Degree d (f i)) (l : Finset κ) :
    Degree d (fun x => ∑ i ∈ l, f i x) := by
  classical
  induction l using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (Degree.const 0).raise (Nat.zero_le _)
  | insert i l e ih =>
    simp only [Finset.sum_insert e]
    exact (h i).add ih

variable [Fintype ι] (c : ι → ℝ) (r : ℝ)

def project (x : ι ⊕ ι → ℝ) (i : ι) := x (.inl i)
noncomputable def defect (i : ι) (x : ι ⊕ ι → ℝ) :=
  (x (.inl i) - c i)^2 + x (.inr i)^2 - r^2
noncomputable def lift (P : (ι → ℝ) → ℝ) (x : ι ⊕ ι → ℝ) :=
  (P (project x))^2 + ∑ i, (defect c r i x)^2

omit [Fintype ι] in
theorem defect_degree (i : ι) : Degree 2 (defect c r i) :=
  shift ((square (shift (.coord (Sum.inl i : ι ⊕ ι)) (c i))).add
    (square (.coord (Sum.inr i : ι ⊕ ι)))) (r^2)

theorem degree (hp : Degree d P) : Degree (2*d+4) (lift c r P) :=
  ((square (rename (κ:=ι ⊕ ι) Sum.inl hp)).raise (by omega)).add
    ((sum (fun i x => defect c r i x ^ 2) (fun i => square (defect_degree c r i))
      Finset.univ).raise (by omega))

theorem nonneg (x : ι ⊕ ι → ℝ) : 0 ≤ lift c r P x :=
  add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem zero (x : ι ⊕ ι → ℝ) :
    lift c r P x = 0 ↔ P (project x) = 0 ∧ ∀ i, (x (.inl i) - c i)^2 + x (.inr i)^2 = r^2 := by
  rw [lift,add_eq_zero_iff_of_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    sq_eq_zero_iff,Finset.sum_sq_eq_zero_iff]
  simp [defect,sub_eq_zero]

variable {r}
theorem bounded (hr : 0 < r) {x : ι ⊕ ι → ℝ} (h : lift c r P x = 0) :
    x ∈ Metric.closedBall (Sum.elim c (fun _ : ι => 0)) r := by
  have e := ((zero c r x).mp h).2
  rw [Metric.mem_closedBall,dist_pi_le_iff hr.le]
  rintro (i|i)
  · rw [Real.dist_eq]
    exact abs_le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq (e i)) hr.le
  · simp only [Real.dist_eq,Sum.elim_inr,sub_zero]
    exact abs_le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans_eq (e i)) hr.le

theorem compact (hp : Degree d P) (hr : 0 < r) : IsCompact {x | lift c r P x = 0} :=
  (isCompact_closedBall (Sum.elim c (fun _ : ι => 0)) r).of_isClosed_subset
    (isClosed_eq (degree c r hp).continuous continuous_const) (fun _ h => bounded c hr h)

theorem projects (hr : 0 < r) :
    project '' {x | lift c r P x = 0} = {x | P x = 0} ∩ Metric.closedBall c r := by
  ext x
  constructor
  · rintro ⟨y,h,rfl⟩
    refine ⟨((zero c r y).mp h).1,?_⟩
    rw [Metric.mem_closedBall,dist_pi_le_iff hr.le]
    exact fun i => (dist_pi_le_iff hr.le).mp (Metric.mem_closedBall.mp (bounded c hr h)) (.inl i)
  · rintro ⟨a,b⟩
    let y := Sum.elim x (fun i => Real.sqrt (r^2 - (x i - c i)^2))
    refine ⟨y,(zero c r y).mpr ⟨a,fun i => ?_⟩,rfl⟩
    have e := (dist_pi_le_iff hr.le).mp (Metric.mem_closedBall.mp b) i
    rw [Real.dist_eq] at e
    have u : (x i - c i)^2 ≤ r^2 := sq_le_sq.mpr (by rwa [abs_of_pos hr])
    simp only [y,Sum.elim_inl,Sum.elim_inr,Real.sq_sqrt (sub_nonneg.mpr u),add_sub_cancel]

end Box

theorem boxed [Fintype ι] (hp : Degree d P) (c : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ F : (ι ⊕ ι → ℝ) → ℝ, Degree (2*d+4) F ∧ (∀ x, 0 ≤ F x) ∧ IsCompact {x | F x = 0} ∧
      (fun x : ι ⊕ ι → ℝ => fun i : ι => x (.inl i)) '' {x | F x = 0} =
        {x | P x = 0} ∩ Metric.closedBall c r :=
  ⟨Box.lift c r P,Box.degree c r hp,Box.nonneg c r,Box.compact c hp hr,Box.projects c hr⟩

#print axioms Degree.continuous
#print axioms boxed
end FiniteDrawing.FiniteZero
