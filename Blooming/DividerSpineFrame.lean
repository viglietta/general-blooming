import DividerSpineRim

noncomputable section
namespace FreeNet.Distributed.DividerSpine.Chain
variable (C D : Chain) {i j : ℕ} {u v : ℝ}

def start := -C.I 0 / C.T
def span := C.lo 0 - C.start
def side (u v : ℝ) := C.Wing (-C.T*v) u
def long (u v : ℝ) := C.span * (u-C.lo 0) + D.span * (v-C.start)

def Frame (u v : ℝ) := C.side u v ∧ D.side v u ∧ 0 ≤ C.long D u v ∧ u+v ≤ 17/10

theorem start_eq : -C.T*C.start = C.I 0 := by
  unfold start
  have h := C.T_pos.ne'
  field_simp

theorem start_bounds : -1/100 < C.start ∧ C.start < 0 := by
  unfold start
  rw [lt_div_iff₀ C.T_pos,div_lt_iff₀ C.T_pos]
  constructor <;> linarith [C.first,C.T_gt]

theorem span_bounds : 99/100 < C.span ∧ C.span < 101/100 := by
  unfold span
  constructor <;> linarith [C.start_bounds,C.start_box]

theorem span_pos : 0 < C.span := by linarith [C.span_bounds]

theorem lo_eq (eq : C.w = D.w) : C.lo 0 = D.lo 0 := by simp [lo,eq]

theorem long_symm (eq : C.w = D.w) (u v : ℝ) :
    C.long D u v = D.long C v u := by
  unfold long span
  rw [C.lo_eq D eq]
  ring

theorem flip (eq : C.w = D.w) : C.Frame D u v ↔ D.Frame C v u := by
  unfold Frame
  rw [C.long_symm D eq,add_comm u v]
  exact ⟨fun h => ⟨h.2.1,h.1,h.2.2⟩,fun h => ⟨h.2.1,h.1,h.2.2⟩⟩

theorem side_min (h : C.side u v) : C.start ≤ v := by
  have e := h.1.1 0 (Nat.zero_le _)
  rw [C.rail_zero,← C.start_eq] at e
  exact le_of_mul_le_mul_left (by linarith only [e] : C.T*C.start ≤ C.T*v) C.T_pos

theorem side_max (h : C.side u v) : u ≤ C.last := C.wing_end h

theorem remote (hu : 9/10 ≤ u) (hz : u ≤ 1003/1000)
    (hv : -2 ≤ v) (hw : v ≤ 8/10) : C.side v u := by
  have left : -C.T*u < -C.T/100 := by
    linarith only [mul_le_mul_of_nonneg_left hu C.T_pos.le,C.T_pos]
  have t : C.rim v ≤ C.rim (8/10) := C.rim_strict.monotone hw
  have r := C.rim_start
  unfold rim at t r
  refine ⟨⟨fun i hi => (left.trans (C.rail_box hi hv (by linarith)).1).le,
    fun i hi => (left.trans (C.join_box hi hv (by linarith)).1).le⟩,?_⟩
  unfold rim
  linarith only [t,r,C.rise_bound,C.T_pos,mul_le_mul_of_nonneg_left hz C.T_pos.le]

theorem extend (h : C.side u v) (hu : C.lo 0 ≤ u) (hv : v ≤ 1/100) :
    C.Frame D u v := by
  have z := (C.side_max h).trans C.last_bounds.2.le
  have y := C.side_min h
  exact ⟨h,D.remote (by linarith [C.start_box]) z (by linarith [C.start_bounds]) (by linarith),
    add_nonneg (mul_nonneg C.span_pos.le (sub_nonneg.mpr hu))
      (mul_nonneg D.span_pos.le (sub_nonneg.mpr y)),by linarith⟩

theorem narrow_side (h : -C.T/100 < -C.T*v) : v < 1/100 :=
  lt_of_mul_lt_mul_left (by linarith only [h] : C.T*v < C.T*(1/100)) C.T_pos.le

theorem attach_frame (hi : i ≤ C.n) :
    (C.Frame D u v ∧ -C.T*v = C.rail i u) ↔ C.Attached i (-C.T*v) u := by
  constructor
  · rintro ⟨h,e⟩
    have lo' : C.lo 0 ≤ u := by
      cases i with
      | zero =>
        rw [C.rail_zero,← C.start_eq] at e
        have ve := mul_left_cancel₀ (neg_ne_zero.mpr C.T_pos.ne') e
        have g := h.2.2.1
        rw [long,ve,sub_self,mul_zero,add_zero,mul_nonneg_iff_of_pos_left C.span_pos,
          sub_nonneg] at g
        exact g
      | succ i =>
        have a := h.1.1.2 i hi
        rw [e] at a
        have z := (C.below_new hi).mp a
        exact (sub_le_sub_right (center_strict.monotone (Nat.zero_le _)) _).trans z
    exact (C.rail_exact hi ⟨lo',C.side_max h.1⟩).mp ⟨h.1.1,e⟩
  · intro h
    have s := C.rail_wing hi h
    have a := (sub_le_sub_right (center_strict.monotone (Nat.zero_le i)) (C.w/2)).trans h.1.1
    change C.lo 0 ≤ u at a
    have box := C.rail_box hi (by linarith [C.start_box] : -2 ≤ u)
      (by linarith [C.wing_end s,C.last_bounds])
    exact ⟨C.extend D s a (C.narrow_side (h.2.symm ▸ box.1)).le,h.2⟩

theorem join_frame (hi : i < C.n) :
    (C.Frame D u v ∧ -C.T*v = C.join i u) ↔ C.Connector i (-C.T*v) u := by
  constructor
  · rintro ⟨h,e⟩
    exact (C.join_exact hi).mp ⟨h.1.1,e⟩
  · intro h
    have s := C.join_wing hi h
    have a := ((sub_le_sub_right (center_strict.monotone (Nat.zero_le i)) (C.w/2)).trans
      (C.lo_lt_hi i).le).trans h.1.1
    change C.lo 0 ≤ u at a
    have box := C.join_box hi (by linarith [C.start_box] : -2 ≤ u)
      (by linarith [C.wing_end s,C.last_bounds])
    exact ⟨C.extend D s a (C.narrow_side (h.2.symm ▸ box.1)).le,h.2⟩

theorem beyond (hi : i < C.n) (h : C.side u v) (he : C.cut i u ≤ -C.T*v) :
    mid i ≤ u ∧ v < 1/100 := by
  have a := (C.join_sign hi).1.mp (he.trans (h.1.2 _ hi))
  have b := C.side_max h
  have l := C.cut_box hi (by linarith [mid_bounds i] : -2 ≤ u) (by linarith [C.last_bounds])
  exact ⟨a,C.narrow_side (l.1.trans_le he)⟩

theorem chord_frame (hi : i < C.n) (he : -C.T*v = C.cut i u) :
    C.Frame D u v ↔ u ∈ Set.Icc (mid i) (C.exit i) := by
  constructor
  · intro h
    apply (C.chord hi).mp
    rw [← he]
    exact h.1
  · intro h
    have s := (C.chord hi).mpr h
    rw [← he] at s
    have a := C.beyond hi s he.ge
    exact C.extend D s (by linarith [C.start_box,mid_bounds i]) a.2.le

theorem opposite (h : C.Frame D u v) (hi : i < C.n) (hj : j < D.n)
    (he : C.cut i u ≤ -C.T*v) (hf : D.cut j v ≤ -D.T*u) : False := by
  have a := (C.beyond hi h.1 he).1
  have b := (D.beyond hj h.2.1 hf).2
  linarith [mid_bounds i]

theorem outside_far (h : C.Frame D u v) (hi : i < C.n) (he : C.cut i u ≤ -C.T*v) :
    1 < u ∧ u < 1003/1000 ∧ -1/100 < v ∧ v < 1/100 := by
  have p := C.beyond hi h.1 he
  exact ⟨(mid_bounds _).1.trans_le p.1,(C.side_max h.1).trans_lt C.last_bounds.2,
    C.start_bounds.1.trans_le (C.side_min h.1),p.2⟩

#print axioms attach_frame
#print axioms join_frame
#print axioms chord_frame
#print axioms opposite
end FreeNet.Distributed.DividerSpine.Chain
