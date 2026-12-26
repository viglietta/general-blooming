import DividerSpineCuts

noncomputable section
namespace FreeNet.Distributed.DividerSpine.Chain
variable (C : Chain) {i j : ℕ} {u x : ℝ}

def OnChain (x u : ℝ) : Prop :=
  (∀ i ≤ C.n, x ≤ C.rail i u) ∧ (∀ i < C.n, x ≤ C.join i u)

def Attached (i : ℕ) (x u : ℝ) : Prop :=
  u ∈ Set.Icc (C.lo i) (C.hi i) ∧ x = C.rail i u

def Connector (i : ℕ) (x u : ℝ) : Prop :=
  u ∈ Set.Icc (C.hi i) (C.lo (i+1)) ∧ x = C.join i u

theorem earlier (h : i < j) (hj : j ≤ C.n) (hu : C.lo j ≤ u) :
    C.rail j u < C.rail i u := by
  apply neg_lt_neg_iff.mp
  apply interval_strict (fun k => -C.rail k u) h
  intro k _ hk
  have ht : mid k < u :=
    (C.mid_lt_lo (by omega)).trans_le
      ((sub_le_sub_right (center_strict.monotone hk) (C.w/2)).trans hu)
  have z := mul_neg_of_pos_of_neg (C.step_pos (by omega : k < C.n)) (sub_neg.mpr ht)
  linarith only [z,C.rail_step k u]

theorem later (h : i < j) (hj : j ≤ C.n) (hu : u ≤ C.hi i) :
    C.rail i u < C.rail j u := by
  apply interval_strict (fun k => C.rail k u) h
  intro k hk hl
  have ht := (hu.trans_lt (C.hi_lt_mid (by omega))).trans_le (mid_strict.monotone hk)
  have z := mul_pos (C.step_pos (by omega : k < C.n)) (sub_pos.mpr ht)
  linarith only [z,C.rail_step k u]

theorem below_old (hi : i < C.n) : C.rail i u ≤ C.join i u ↔ u ≤ C.hi i := by
  have p : 0 < step C.I i / 2 := by linarith [C.step_pos hi]
  rw [join,le_add_iff_nonneg_right,mul_nonneg_iff_of_pos_left p,sub_nonneg]

theorem below_new (hi : i < C.n) :
    C.rail (i+1) u ≤ C.join i u ↔ C.lo (i+1) ≤ u := by
  have p : 0 < step C.I i / 2 := by linarith [C.step_pos hi]
  rw [← sub_nonneg,C.join_step,mul_nonneg_iff_of_pos_left p,sub_nonneg]

theorem rail_min (hi : i ≤ C.n) (hu : u ∈ Set.Icc (C.lo i) (C.hi i))
    (hj : j ≤ C.n) (hne : j ≠ i) : C.rail i u < C.rail j u := by
  rcases lt_or_gt_of_ne hne with h|h
  · exact C.earlier h hi hu.1
  · exact C.later h hj hu.2

theorem rail_on (hi : i ≤ C.n) (hu : u ∈ Set.Icc (C.lo i) (C.hi i)) :
    C.OnChain (C.rail i u) u := by
  have hr (j) (hj : j ≤ C.n) : C.rail i u ≤ C.rail j u := by
    by_cases h : j = i
    · rw [h]
    · exact (C.rail_min hi hu hj h).le
  refine ⟨hr,?_⟩
  intro j hj
  rcases lt_or_ge j i with e|e
  · apply (hr _ hj).trans ((C.below_new hj).mpr _)
    exact (sub_le_sub_right (center_strict.monotone e) _).trans hu.1
  · apply (hr _ hj.le).trans ((C.below_old hj).mpr _)
    exact hu.2.trans (add_le_add_left (center_strict.monotone e) _)

theorem join_on (hi : i < C.n) (hu : u ∈ Set.Icc (C.hi i) (C.lo (i+1))) :
    C.OnChain (C.join i u) u := by
  have p : 0 < step C.I i / 2 := by linarith [C.step_pos hi]
  have a : C.join i u ≤ C.rail i u :=
    add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos p.le (sub_nonpos.mpr hu.1))
  have b : C.join i u ≤ C.rail (i+1) u := by
    rw [← sub_nonpos,C.join_step]
    exact mul_nonpos_of_nonneg_of_nonpos p.le (sub_nonpos.mpr hu.2)
  have hr (j) (hj : j ≤ C.n) : C.join i u ≤ C.rail j u := by
    rcases lt_trichotomy j i with h|rfl|h
    · exact a.trans (C.earlier h hi.le ((C.lo_lt_hi i).le.trans hu.1)).le
    · exact a
    rcases Nat.eq_or_lt_of_le h with e|e
    · exact e ▸ b
    · exact b.trans (C.later e hj (hu.2.trans (C.lo_lt_hi _).le)).le
  refine ⟨hr,?_⟩
  intro j hj
  rcases lt_trichotomy j i with h|rfl|h
  · have z := ((C.lo_lt_hi i).le.trans hu.1)
    exact (hr _ hj).trans ((C.below_new hj).mpr
      ((sub_le_sub_right (center_strict.monotone h) _).trans z))
  · exact le_refl _
  · have z := hu.2.trans (C.lo_lt_hi _).le
    exact (hr _ hj.le).trans ((C.below_old hj).mpr
      (z.trans (add_le_add_left (center_strict.monotone h) _)))

theorem join_exact (hi : i < C.n) :
    C.OnChain x u ∧ x = C.join i u ↔ C.Connector i x u := by
  constructor
  · rintro ⟨h,rfl⟩
    have p : 0 < step C.I i / 2 := by linarith [C.step_pos hi]
    have a := h.1 _ hi.le
    have b := h.1 _ hi
    rw [join,add_le_iff_nonpos_right] at a
    rw [← sub_nonpos,C.join_step] at b
    exact ⟨⟨le_of_not_gt (fun h => (mul_pos p (sub_pos.mpr h)).not_ge a),
      le_of_not_gt (fun h => (mul_pos p (sub_pos.mpr h)).not_ge b)⟩,rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨C.join_on hi h,rfl⟩

theorem rail_exact (hi : i ≤ C.n) (hu : u ∈ Set.Icc (C.lo 0) C.last) :
    C.OnChain x u ∧ x = C.rail i u ↔ C.Attached i x u := by
  constructor
  · rintro ⟨h,rfl⟩
    refine ⟨⟨?_,?_⟩,rfl⟩
    · cases i with
      | zero => exact hu.1
      | succ j => exact (C.below_new hi).mp (h.2 _ hi)
    · rcases hi.eq_or_lt with e|e
      · subst i; exact hu.2
      · exact (C.below_old e).mp (h.2 _ e)
  · rintro ⟨h,rfl⟩
    exact ⟨C.rail_on hi h,rfl⟩

theorem rail_cut_sign (hi : i < C.n) (hj : j ≤ C.n) (a : C.Attached j x u) :
    (j ≤ i → x < C.cut i u) ∧ (i < j → C.cut i u < x) := by
  obtain ⟨hu,rfl⟩ := a
  constructor
  · intro e
    have h := hu.2.trans (add_le_add_left (center_strict.monotone e) (C.w/2))
    exact ((C.rail_on hj hu).1 _ hi.le).trans_lt (C.before_cut hi h)
  · intro e
    have p : j-1 < C.n := by omega
    have f : C.cut (j-1) u < C.rail j u := by
      have h := @after_cut C (j-1) u p
      rw [show j-1+1 = j by omega] at h
      exact h hu.1 (hu.2.trans (C.last_hi hj))
    rcases Nat.eq_or_lt_of_le (show i ≤ j-1 by omega) with he|he
    · rwa [he]
    · exact (C.cut_order he p (hu.2.trans (C.last_hi hj))).trans f

#print axioms rail_exact
#print axioms join_exact
#print axioms rail_cut_sign
end FreeNet.Distributed.DividerSpine.Chain
