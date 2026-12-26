import DividerSpineFrame

noncomputable section
namespace FreeNet.Distributed.DividerSpine

def mix (t x y : ℝ) := (1-t)*x + t*y

theorem mix_le {t a b c d : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (ha : a ≤ b) (hc : c ≤ d) : mix t a c ≤ mix t b d :=
  add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hc ht.1)

theorem mix_exists {a b u : ℝ} (ab : a < b) (hu : u ∈ Set.Icc a b) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, mix t a b = u := by
  have p := sub_pos.mpr ab
  refine ⟨(u-a)/(b-a),⟨div_nonneg (sub_nonneg.mpr hu.1) p.le,?_⟩,?_⟩
  · rw [div_le_iff₀ p]
    linarith [hu.2]
  · unfold mix
    field_simp
    ring

namespace Chain
variable (C D : Chain) {i : ℕ} {u v x y t : ℝ}

theorem mix_side (ht : t ∈ Set.Icc (0:ℝ) 1) (a : C.side u v) (b : C.side x y) :
    C.side (mix t u x) (mix t v y) := by
  refine ⟨⟨fun i hi => ?_,fun i hi => ?_⟩,?_⟩
  · have h := mix_le ht (a.1.1 i hi) (b.1.1 i hi)
    unfold rail mix at *
    linarith only [h]
  · have h := mix_le ht (a.1.2 i hi) (b.1.2 i hi)
    unfold join rail mix at *
    linarith only [h]
  · have h := mix_le ht a.2 b.2
    unfold rim mix at *
    linarith only [h]

theorem mix_long (u v x y t : ℝ) :
    C.long D (mix t u x) (mix t v y) = mix t (C.long D u v) (C.long D x y) := by
  unfold long mix
  ring

theorem mix_frame (ht : t ∈ Set.Icc (0:ℝ) 1) (a : C.Frame D u v) (b : C.Frame D x y) :
    C.Frame D (mix t u x) (mix t v y) := by
  refine ⟨C.mix_side ht a.1 b.1,D.mix_side ht a.2.1 b.2.1,?_,?_⟩
  · rw [mix_long]
    simpa [mix] using mix_le ht a.2.2.1 b.2.2.1
  · have h := mix_le ht a.2.2.2 b.2.2.2
    unfold mix at *
    linarith only [h]

theorem front_corner : C.Frame D (C.lo 0) C.start := by
  apply ((C.attach_frame D (Nat.zero_le _)).mpr _).1
  exact ⟨⟨le_refl _,(C.lo_lt_hi _).le⟩,by rw [C.rail_zero,C.start_eq]⟩

theorem back_corner : C.Frame D C.last (-C.finish/C.T) := by
  apply ((C.attach_frame D (le_refl _)).mpr _).1
  refine ⟨⟨(C.lo_lt_hi _).le,le_refl _⟩,?_⟩
  change -C.T * (-C.finish/C.T) = C.finish
  have := C.T_pos.ne'
  field_simp

theorem bridge_corner : C.Frame D (9/10) (8/10) := by
  have e : -C.T*(8/10) = C.rim (9/10) := by rw [rim_start]; ring
  refine ⟨?_,D.remote (le_refl _) (by norm_num) (by norm_num) (le_refl _),?_,by norm_num⟩
  · unfold side
    rw [e]
    exact C.rim_chain (by linarith [C.last_bounds])
  · unfold long
    have a := mul_lt_mul_of_pos_left C.start_box.2 C.span_pos
    have b := mul_neg_of_pos_of_neg D.span_pos C.start_bounds.2
    linarith only [a,b,C.span_bounds.2,D.span_bounds.1]

theorem long_exact (eq : C.w = D.w) (he : C.long D u v = 0) :
    C.Frame D u v ↔ u ∈ Set.Icc D.start (C.lo 0) := by
  constructor
  · intro h
    refine ⟨D.side_min h.2.1,?_⟩
    have a := mul_nonneg D.span_pos.le (sub_nonneg.mpr (C.side_min h.1))
    by_contra! e
    unfold long at he
    linarith only [he,a,mul_pos C.span_pos (sub_pos.mpr e)]
  · intro h
    obtain ⟨s,hs,es⟩ := mix_exists (by linarith [D.start_bounds,C.start_box]) h
    have f := C.mix_frame D hs ((C.flip D eq).mpr (D.front_corner C)) (C.front_corner D)
    have l := C.mix_long D D.start (D.lo 0) (C.lo 0) C.start s
    rw [es] at f l
    have g : C.long D D.start (D.lo 0) = 0 := by rw [C.long_symm D eq]; simp [long]
    rw [g,show C.long D (C.lo 0) C.start = 0 by simp [long]] at l
    have z : mix s (D.lo 0) C.start = v := by
      apply mul_left_cancel₀ D.span_pos.ne'
      unfold long at he l
      simp only [mix,mul_zero,add_zero] at l
      unfold mix
      linarith only [l,he]
    rwa [z] at f

theorem sum_below (hu : u < 9/10) (he : -C.T*v = C.rim u) : 17/10 < u+v := by
  have g := C.rim_start
  unfold rim at he g
  apply lt_of_mul_lt_mul_left _ C.T_pos.le
  have m := mul_lt_mul_of_pos_right C.rise_bound (sub_pos.mpr hu)
  linarith only [m,he,g,mul_pos C.T_pos (sub_pos.mpr hu)]

theorem sum_above (hu : 9/10 < u) (h : C.side u v) : u+v < 17/10 := by
  have g := C.rim_start
  have he := h.2
  unfold rim at he g
  apply lt_of_mul_lt_mul_left _ C.T_pos.le
  have m := mul_lt_mul_of_pos_right C.rise_bound (sub_pos.mpr hu)
  linarith only [m,he,g,mul_pos C.T_pos (sub_pos.mpr hu)]

theorem rim_exact (he : -C.T*v = C.rim u) :
    C.Frame D u v ↔ u ∈ Set.Icc (9/10) C.last := by
  constructor
  · intro h
    exact ⟨le_of_not_gt (fun e => (C.sum_below e he).not_ge h.2.2.2),C.side_max h.1⟩
  · intro h
    obtain ⟨s,hs,es⟩ := mix_exists (by linarith [C.last_bounds]) h
    have f := C.mix_frame D hs (C.bridge_corner D) (C.back_corner D)
    have z : mix s (8/10) (-C.finish/C.T) = v := by
      apply mul_left_cancel₀ (neg_ne_zero.mpr C.T_pos.ne')
      rw [he,← es]
      have a : -C.T*(-C.finish/C.T) = C.finish := by have := C.T_pos.ne'; field_simp
      have b := C.rim_start
      unfold mix rim at *
      linarith only [congrArg (s * ·) a,b,congrArg (s * ·) b]
    rwa [z,es] at f

theorem bridge_exact (eq : C.w = D.w) (he : u+v = 17/10) :
    C.Frame D u v ↔ u ∈ Set.Icc (8/10) (9/10) := by
  constructor
  · intro h
    constructor
    · by_contra! e
      have z := D.sum_above (by linarith : 9/10 < v) h.2.1
      linarith
    · exact le_of_not_gt (fun e => (C.sum_above e h.1).ne he)
  · intro h
    obtain ⟨s,hs,es⟩ := mix_exists (by norm_num) h
    have f := C.mix_frame D hs ((C.flip D eq).mpr (D.bridge_corner C)) (C.bridge_corner D)
    have z : mix s (9/10) (8/10) = v := by unfold mix at *; linarith
    rwa [z,es] at f

#print axioms mix_frame
#print axioms long_exact
#print axioms rim_exact
#print axioms bridge_exact
end Chain
end FreeNet.Distributed.DividerSpine
