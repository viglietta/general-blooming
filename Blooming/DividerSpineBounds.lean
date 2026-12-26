import DividerSpineRails

noncomputable section
namespace FreeNet.Distributed.DividerSpine

theorem pitch_size (i : ℕ) : (i+1:ℝ) * pitch i ≤ 1/1000 := by
  induction i with
  | zero => norm_num [pitch]
  | succ i ih =>
    rw [pitch_step,Nat.cast_succ]
    have h : 0 ≤ (i:ℝ)*pitch i := mul_nonneg (Nat.cast_nonneg _) (pitch_pos _).le
    linarith [pitch_pos i]

namespace Chain
variable (C : Chain) {i : ℕ} {u : ℝ}

def T := 1/C.w

theorem T_mul : C.T * C.w = 1 := div_mul_cancel₀ _ C.width.ne'

theorem big : 100000 * (C.n+1:ℝ) < C.T := by
  apply lt_of_mul_lt_mul_right _ C.width.le
  rw [T_mul]
  linarith [mul_lt_mul_of_pos_left C.small (by positivity : 0 < (C.n+1:ℝ)),pitch_size C.n]

theorem T_gt : 100000 < C.T := by linarith [C.big,Nat.cast_nonneg (α:=ℝ) C.n]

theorem T_pos : 0 < C.T := by linarith [C.T_gt]

theorem slope_bound (h : i ≤ C.n) :
    0 ≤ slope C.I i ∧ slope C.I i ≤ 2*(i:ℝ) := by
  induction i with
  | zero => simp [slope]
  | succ i ih =>
    rw [slope,Nat.cast_succ]
    constructor <;> linarith [ih (by omega),C.regular i h]

theorem intercept_bound (h : i ≤ C.n) :
    0 < C.I i ∧ C.I i < 2 * (i+1:ℝ) := by
  induction i with
  | zero => simpa using C.first
  | succ i ih =>
    have e : step C.I i * mid i = C.I (i+1)-C.I i :=
      div_mul_cancel₀ _ (by linarith [(mid_bounds i).1])
    have p : 0 < mid i := by linarith [(mid_bounds i).1]
    rw [Nat.cast_succ]
    constructor
    · linarith only [e,mul_pos (C.step_pos h) p,(ih (by omega)).1]
    · linarith only [e,mul_lt_mul_of_pos_right (C.regular i h).2 p,
        (mid_bounds i).2,(ih (by omega)).2]

theorem line_box {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (la : a < 4*(C.n+1:ℝ)) (lb : b ≤ 4*(C.n+1:ℝ))
    (hu : -2 ≤ u) (hv : u ≤ 2) :
    -C.T/100 < a-b*u ∧ a-b*u < C.T/100 := by
  have e := mul_le_mul_of_nonneg_left hu hb
  have f := mul_le_mul_of_nonneg_left hv hb
  constructor <;> linarith only [e,f,C.big,ha,hb,la,lb,C.T_pos]

theorem rail_box (h : i ≤ C.n) (hu : -2 ≤ u) (hv : u ≤ 2) :
    -C.T/100 < C.rail i u ∧ C.rail i u < C.T/100 := by
  have e : (i:ℝ) ≤ C.n := by exact_mod_cast h
  have a := C.intercept_bound h
  have b := C.slope_bound h
  exact C.line_box a.1 b.1 (by linarith) (by linarith) hu hv

theorem cut_box (h : i < C.n) (hu : -2 ≤ u) (hv : u ≤ 2) :
    -C.T/100 < C.cut i u ∧ C.cut i u < C.T/100 := by
  have e : ((i+1:ℕ):ℝ) ≤ C.n := by exact_mod_cast (show i+1 ≤ C.n from h)
  have a := C.intercept_bound h
  have b := C.slope_bound h
  have f := C.adjust_bounds h
  unfold cut
  apply C.line_box _ _ _ _ hu hv <;> linarith [Nat.cast_nonneg (α:=ℝ) C.n]

theorem rail_anti (hi : i ≤ C.n) : Antitone (C.rail i) := by
  intro a b h
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left h (C.slope_bound hi).1) _

theorem join_strict (hi : i < C.n) : StrictAnti (C.join i) := by
  intro a b h
  exact add_lt_add_of_le_of_lt (C.rail_anti hi.le h.le)
    (mul_lt_mul_of_pos_left (sub_lt_sub_left h _) (by linarith [C.step_pos hi]))

theorem cut_strict (hi : i < C.n) : StrictAnti (C.cut i) := by
  intro a b h
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left h
    (add_pos_of_nonneg_of_pos (C.slope_bound hi).1 (C.adj_pos hi))) _

theorem chain_anti {x a b : ℝ} (ha : a ≤ b) (hx : C.OnChain x b) : C.OnChain x a :=
  ⟨fun i hi => (hx.1 i hi).trans (C.rail_anti hi ha),
   fun i hi => (hx.2 i hi).trans ((C.join_strict hi).antitone ha)⟩

def finish := C.rail C.n C.last

theorem last_on : C.OnChain C.finish C.last :=
  C.rail_on (le_refl _) ⟨(C.lo_lt_hi _).le,le_refl _⟩

theorem finish_box : -C.T/100 < C.finish ∧ C.finish < C.T/100 :=
  C.rail_box (le_refl _) (by linarith [C.last_bounds]) (by linarith [C.last_bounds])

theorem start_box : 99/100 < C.lo 0 ∧ C.lo 0 < 1 := by
  unfold lo; rw [center_zero]; constructor <;> linarith [C.short,C.width]

theorem rail_zero (u : ℝ) : C.rail 0 u = C.I 0 := by simp [rail,slope]

theorem join_box (h : i < C.n) (hu : -2 ≤ u) (hv : u ≤ 2) :
    -C.T/100 < C.join i u ∧ C.join i u < C.T/100 := by
  have z := C.slope_bound h.le
  have a := C.intercept_bound h.le
  have b := C.regular i h
  have e : (i:ℝ) ≤ C.n := by exact_mod_cast h.le
  have f : 0 < C.hi i ∧ C.hi i < 2 := by
    unfold hi
    constructor <;> linarith [center_bounds i,C.width,C.short]
  have m : C.join i u = (C.I i + step C.I i / 2 * C.hi i) -
      (slope C.I i + step C.I i / 2) * u := by unfold join rail; ring
  rw [m]
  apply C.line_box _ _ _ _ hu hv
  · linarith [mul_pos (C.step_pos h) f.1]
  · linarith
  · linarith [mul_lt_mul_of_pos_left f.2 (C.step_pos h),Nat.cast_nonneg (α:=ℝ) C.n]
  · linarith [Nat.cast_nonneg (α:=ℝ) C.n]

#print axioms rail_box
#print axioms cut_box
#print axioms join_box
end Chain
end FreeNet.Distributed.DividerSpine
