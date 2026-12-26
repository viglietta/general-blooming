import SolverSectionLimit
import SolverSignTupleLift
import SolverRationalGrid
import SolverAxisFamily

namespace Bridge.Workspace.Envelope
open Filter Finset FiniteDrawing.FiniteZero Thom Rational
noncomputable section

structure Plane (D : ℕ) (F : ℝ → ℝ → ℝ) : Prop where
  first : ∀ t, Bounded D (fun v => F v t)
  second : ∀ v, Bounded D (F v)
  tail : ∀ᶠ v in atTop, ∀ᶠ t in atTop, F v t ≠ 0

variable {D E M N : ℕ} {F G : ℝ → ℝ → ℝ}

theorem Plane.mul (f : Plane D F) (g : Plane E G) : Plane (D+E) (fun v t => F v t * G v t) := by
  refine ⟨fun t => (f.first t).mul (g.first t),fun v => (f.second v).mul (g.second v),?_⟩
  filter_upwards [f.tail,g.tail] with v vf vg
  filter_upwards [vf,vg] with t a b
  exact mul_ne_zero a b

theorem Plane.prod {f : ℕ → ℝ → ℝ → ℝ} (n : ℕ) (h : ∀ j < n, Plane D (f j)) :
    Plane (n*D) (fun v t => ∏ j ∈ range n, f j v t) := by
  induction n with
  | zero =>
    simp only [zero_mul,range_zero,prod_empty]
    exact ⟨fun _ => Bounded.const 1,fun _ => Bounded.const 1,
      Eventually.of_forall fun _ => Eventually.of_forall fun _ => one_ne_zero⟩
  | succ n ih =>
    simp only [Nat.succ_mul,prod_range_succ]
    exact (ih (fun j hj => h j (Nat.lt_succ_of_lt hj))).mul (h n (Nat.lt_succ_self n))

theorem val_degree (d : ℕ) (f : ℕ → ℝ) : Bounded d (value d f) := by
  have id : Bounded 1 (fun x => x) := by simpa using Bounded.linear 1
  unfold value
  refine Bounded.sum_bounded (v:=fun i x => f i * x^i) _ ?_
  intro i hi
  exact ((Bounded.const (f i)).mul (id.pow i)).mono (by simpa using Nat.le_of_lt_succ hi)

theorem val_tail {d : ℕ} {f : ℕ → ℝ} (h : ∃ i ≤ d, f i ≠ 0) :
    ∀ᶠ x in atTop, value d f x ≠ 0 := by
  obtain ⟨u,hu⟩ := (root_count h).1.bddAbove
  exact (eventually_gt_atTop u).mono fun x hx zero => hx.not_ge (hu zero)

theorem Plane.of_table {g : Polar.Table} (nz : Param.BivarNZ M N g) :
    Plane (M+N) (Param.Bivariate M N g) := by
  let c (b i : ℕ) := (g b i : ℝ)
  refine ⟨?_,fun v => (val_degree N (fun b => value M (c b) v)).mono (Nat.le_add_left _ _),?_⟩
  · intro t
    simp only [Param.Bivariate,Sweep.transpose_value]
    exact (val_degree M _).mono (Nat.le_add_right _ _)
  · obtain ⟨b,hb,i,hi,ne⟩ := nz
    have h : c b i ≠ 0 := by unfold c; exact_mod_cast ne
    filter_upwards [val_tail (d:=M) (f:=c b) ⟨i,hi,h⟩] with v hv
    exact val_tail (d:=N) (f:=fun l => value M (c l) v) ⟨b,hb,hv⟩

theorem Plane.nonzero {g : Polar.Table} {d : ℕ} (h : Plane D F)
    (law : ∀ v t, F v t ≠ 0 → Param.Bivariate d d g v t ≠ 0) : Param.BivarNZ d d g := by
  obtain ⟨v,hv⟩ := h.tail.exists
  obtain ⟨t,ht⟩ := hv.exists
  by_contra fail
  apply law v t ht
  unfold Param.Bivariate Extremum.twoValue value
  apply sum_eq_zero
  intro b hb
  apply mul_eq_zero_of_left
  apply sum_eq_zero
  intro i hi
  have zero : g b i = 0 := by_contra fun ne =>
    fail ⟨b,Nat.le_of_lt_succ (mem_range.mp hb),i,Nat.le_of_lt_succ (mem_range.mp hi),ne⟩
  simp [zero]

#print axioms Plane.of_table
#print axioms Plane.prod
end
end Bridge.Workspace.Envelope
