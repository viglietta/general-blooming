import SolverFinite

namespace FiniteDrawing.FiniteZero
open Signs Set
variable {ι : Type}

def roots (D : ℕ) (f : ι → (ι → ℝ) → ℝ) :=
  {p : ℝ × (ι → ℝ) | 0 < p.1 ∧ ∀ i, p.1 * (p.2 i)^(D+1) = f i p.2}

namespace Fiber
abbrev Key (ι : Type) := Bool ⊕ (ι ⊕ ι)
def spatial (z : Key ι → ℝ) := fun i : ι ⊕ ι => z (.inr i)
def project (z : Key ι → ℝ) := (z (.inl true),Box.project (spatial z))

theorem project_cont : Continuous (project (ι:=ι)) :=
  (continuous_apply _).prodMk (continuous_pi fun _ => continuous_apply _)

private theorem power {κ : Type} (i : κ) (n : ℕ) :
    Degree n (fun z => z i ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact .const _
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul (.coord i)

def zeroFn : (ι → ℝ) → ℝ := fun _ => 0
variable [Fintype ι] (D : ℕ) (f : ι → (ι → ℝ) → ℝ) (x : ι → ℝ) (r : ℝ)

noncomputable def eqn (z : Key ι → ℝ) :=
  (z (.inl true) * z (.inl false)^2 - 1)^2 +
  ((∑ i, (z (.inl true) * ((project z).2 i)^(D+1) - f i (project z).2)^2) +
   Box.lift x r zeroFn (spatial z))

theorem degree (hf : ∀ i, Degree D (f i)) : Degree (2*D+6) (eqn D f x r) := by
  have u (i : ι) : Degree (D+2) (fun z : Key ι → ℝ =>
      z (.inl true) * ((project z).2 i)^(D+1) - f i (project z).2) := by
    have a := (Degree.coord (Sum.inl true : Key ι)).mul
      (power (Sum.inr (.inl i)) (D+1))
    have b := (Degree.const (-1)).mul
      (Box.rename (fun j : ι => (Sum.inr (.inl j) : Key ι)) (hf i))
    have w := (a.raise (show 1+(D+1) ≤ D+2 by omega)).add (b.raise (by omega))
    simp only [neg_one_mul,sub_eq_add_neg] at w ⊢
    exact w
  have v := Box.rename (κ:=Key ι) Sum.inr (Box.degree x r (P:=zeroFn) (.const 0))
  have h := Box.square (Box.shift ((Degree.coord (Sum.inl true : Key ι)).mul
    (power (.inl false) 2)) 1)
  unfold eqn
  apply Degree.add (h.raise (by omega))
  apply Degree.add _ (v.raise (by omega))
  apply Box.sum
  intro i
  exact (Box.square (u i)).raise (by omega)

theorem zero (z : Key ι → ℝ) : eqn D f x r z = 0 ↔
    z (.inl true) * z (.inl false)^2 = 1 ∧
    (∀ i, z (.inl true) * ((project z).2 i)^(D+1) = f i (project z).2) ∧
    Box.lift x r zeroFn (spatial z) = 0 := by
  have b := Box.nonneg (P:=zeroFn) x r (spatial z)
  rw [eqn,add_eq_zero_iff_of_nonneg (sq_nonneg _)
      (add_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) b),
    sq_eq_zero_iff,sub_eq_zero,add_eq_zero_iff_of_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) b,
    Finset.sum_sq_eq_zero_iff]
  simp only [Finset.mem_univ,forall_const,sub_eq_zero]

theorem image (hr : 0 < r) :
    project '' {z | eqn D f x r z = 0} = roots D f ∩ Prod.snd ⁻¹' Metric.closedBall x r := by
  have spatial_image := Box.projects (P:=zeroFn) x hr
  ext p
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨a,b,c⟩ := (zero D f x r z).mp hz
    have pos : 0 < z (.inl true) :=
      pos_of_mul_pos_left (a.symm ▸ (show (0 : ℝ) < 1 from zero_lt_one)) (sq_nonneg _)
    refine ⟨⟨pos,b⟩,?_⟩
    have m : (project z).2 ∈ Box.project '' {w | Box.lift x r zeroFn w = 0} :=
      ⟨spatial z,c,rfl⟩
    rw [spatial_image] at m
    exact m.2
  · rintro ⟨⟨a,b⟩,c⟩
    have m : p.2 ∈ {z | zeroFn z = 0} ∩ Metric.closedBall x r := ⟨rfl,c⟩
    rw [← spatial_image] at m
    obtain ⟨w,hw,e⟩ := m
    let z : Key ι → ℝ := Sum.elim (fun t => if t then p.1 else Real.sqrt p.1⁻¹) w
    have h : project z = p := Prod.ext rfl e
    refine ⟨z,(zero D f x r z).mpr ⟨?_,?_,hw⟩,h⟩
    · change p.1 * (Real.sqrt p.1⁻¹)^2 = 1
      rw [Real.sq_sqrt (inv_nonneg.mpr a.le),mul_inv_cancel₀ a.ne']
    · rw [h]
      exact b
end Fiber

theorem fiber_few [Fintype ι] {D : ℕ} {f : ι → (ι → ℝ) → ℝ}
    (hf : ∀ i, Degree D (f i)) (x : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    Few (roots D f ∩ Prod.snd ⁻¹' Metric.closedBall x r) := by
  rw [← Fiber.image D f x r hr]
  exact (polynomial_few ⟨_,Fiber.degree D f x r hf⟩).image Fiber.project_cont.continuousOn

#print axioms Fiber.degree
#print axioms Fiber.image
#print axioms fiber_few
end FiniteDrawing.FiniteZero
