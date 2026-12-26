import DividerSpineBounds

noncomputable section
namespace FreeNet.Distributed.DividerSpine.Chain
variable (C : Chain) {i j : ℕ} {u x : ℝ}

def rise := (C.finish + 4/5*C.T)/(C.last-9/10)
def rim (u : ℝ) := C.finish + C.rise*(u-C.last)

def Wing (x u : ℝ) := C.OnChain x u ∧ C.rim u ≤ x

theorem rise_mul : C.rise*(C.last-9/10) = C.finish + 4/5*C.T :=
  div_mul_cancel₀ _ (by linarith [C.last_bounds])

theorem rise_bound : 7*C.T < C.rise := by
  apply lt_of_mul_lt_mul_right _ (by linarith [C.last_bounds] : 0 ≤ C.last-9/10)
  rw [rise_mul]
  linarith only [mul_lt_mul_of_pos_left C.last_bounds.2 C.T_pos,C.finish_box.1,C.T_pos]

theorem rise_pos : 0 < C.rise := by linarith [C.rise_bound,C.T_pos]

theorem rim_start : C.rim (9/10) = -(4/5)*C.T := by
  unfold rim
  linarith only [C.rise_mul]

theorem rim_last : C.rim C.last = C.finish := by simp [rim]

theorem rim_strict : StrictMono C.rim := by
  intro a b h
  exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right h _) C.rise_pos) _

theorem rim_chain (hu : u ≤ C.last) : C.Wing (C.rim u) u := by
  have h := C.chain_anti hu C.last_on
  have e := (C.rim_strict.monotone hu).trans C.rim_last.le
  exact ⟨⟨fun k hk => e.trans (h.1 _ hk),fun k hk => e.trans (h.2 _ hk)⟩,le_refl _⟩

theorem wing_end (h : C.Wing x u) : u ≤ C.last := by
  by_contra! e
  have a := (h.2.trans (h.1.1 C.n (le_refl _))).trans (C.rail_anti (le_refl _) e.le)
  exact (C.rim_strict e).not_ge (a.trans C.rim_last.ge)

theorem wing_last (h : C.Wing x C.last) : x = C.finish :=
  le_antisymm (h.1.1 _ (le_refl _)) (C.rim_last.ge.trans h.2)

theorem rail_wing (hi : i ≤ C.n) (h : C.Attached i x u) : C.Wing x u := by
  have h' := C.rim_chain (h.1.2.trans (C.last_hi hi))
  rw [h.2]
  exact ⟨C.rail_on hi h.1,h'.1.1 _ hi⟩

theorem join_wing (hi : i < C.n) (h : C.Connector i x u) : C.Wing x u := by
  have h' := C.rim_chain (h.1.2.trans ((C.lo_lt_hi _).le.trans (C.last_hi hi)))
  rw [h.2]
  exact ⟨C.join_on hi h.1,h'.1.2 _ hi⟩

theorem rim_before (hi : i < C.n) : C.rim (mid i) < C.cut i (mid i) := by
  have m := C.mid_lt_last hi
  rw [C.cut_mid]
  exact (C.rim_strict m).trans_le
    (C.rim_last.le.trans ((C.chain_anti m.le C.last_on).2 _ hi))

def exit (i : ℕ) := C.last - (C.finish-C.cut i C.last) /
  (C.rise + slope C.I (i+1) + C.adjust i)

theorem exit_eq (hi : i < C.n) : C.rim (C.exit i) = C.cut i (C.exit i) := by
  have p : 0 < C.rise + slope C.I (i+1) + C.adjust i :=
    add_pos (add_pos_of_pos_of_nonneg C.rise_pos (C.slope_bound hi).1) (C.adj_pos hi)
  have e : (C.last-C.exit i)*(C.rise + slope C.I (i+1) + C.adjust i) =
      C.finish-C.cut i C.last := by
    rw [exit,sub_sub_cancel,div_mul_cancel₀ _ p.ne']
  unfold rim cut at *
  linarith only [e]

theorem rim_le_cut (hi : i < C.n) : C.rim u ≤ C.cut i u ↔ u ≤ C.exit i := by
  constructor
  · intro h
    by_contra! e
    exact (C.rim_strict e).not_ge
      ((h.trans (C.cut_strict hi e).le).trans (C.exit_eq hi).ge)
  · intro e
    exact (C.rim_strict.monotone e).trans
      ((C.exit_eq hi).le.trans ((C.cut_strict hi).antitone e))

theorem cut_le_rim (hi : i < C.n) : C.cut i u ≤ C.rim u ↔ C.exit i ≤ u := by
  constructor
  · intro h
    by_contra! e
    exact (C.rim_strict e).not_ge ((C.exit_eq hi).le.trans ((C.cut_strict hi e).le.trans h))
  · intro e
    exact ((C.cut_strict hi).antitone e).trans
      ((C.exit_eq hi).ge.trans (C.rim_strict.monotone e))

theorem exit_range (hi : i < C.n) : mid i < C.exit i ∧ C.exit i < C.last := by
  constructor
  · exact lt_of_not_ge fun h => (C.rim_before hi).not_ge ((C.cut_le_rim hi).mpr h)
  · exact lt_of_not_ge fun h => (C.last_rail hi).not_ge
      (C.rim_last.ge.trans ((C.rim_le_cut hi).mpr h))

theorem exit_strict (h : i < j) (hj : j < C.n) : C.exit i < C.exit j := by
  have hi : i < C.n := h.trans hj
  have g := C.cut_order h hj (C.exit_range hi).2.le
  exact lt_of_not_ge fun e => g.not_ge (((C.cut_le_rim hj).mpr e).trans (C.exit_eq hi).le)

private theorem inside {a b l r z : ℝ} (hl : 0 ≤ a+b*l) (hr : 0 < a+b*r)
    (lo : l < z) (hi : z ≤ r) : 0 < a + b*z := by
  rcases lt_or_ge 0 b with p|p
  · linarith only [hl,mul_lt_mul_of_pos_left lo p]
  · linarith only [hr,mul_le_mul_of_nonpos_left hi p]

theorem mid_on (hi : i < C.n) : C.OnChain (C.cut i (mid i)) (mid i) := by
  rw [C.cut_mid]
  exact C.join_on hi ⟨(C.hi_lt_mid hi.le).le,(C.mid_lt_lo hi.le).le⟩

theorem cut_interior (hi : i < C.n) (ha : mid i < u) (hb : u ≤ C.last) :
    (∀ j ≤ C.n, C.cut i u < C.rail j u) ∧ (∀ j < C.n, C.cut i u < C.join j u) := by
  have p : C.cut i C.last < C.finish := C.last_rail hi
  constructor
  · intro j hj
    have a := (C.mid_on hi).1 _ hj
    have b := p.trans_le (C.last_on.1 _ hj)
    unfold cut rail at a b ⊢
    have l := @inside (C.I j-C.I (i+1)-1/2)
      (slope C.I (i+1)+C.adjust i-slope C.I j) (mid i) C.last u (by linarith only [a]) (by linarith only [b]) ha hb
    linarith only [l]
  · intro j hj
    have a := (C.mid_on hi).2 _ hj
    have b := p.trans_le (C.last_on.2 _ hj)
    unfold cut join rail at a b ⊢
    have l := @inside (C.I j-C.I (i+1)-1/2 + step C.I j/2*C.hi j)
      (slope C.I (i+1)+C.adjust i-slope C.I j-step C.I j/2) (mid i) C.last u
      (by linarith only [a]) (by linarith only [b]) ha hb
    linarith only [l]

theorem chord (hi : i < C.n) : C.Wing (C.cut i u) u ↔ u ∈ Set.Icc (mid i) (C.exit i) := by
  constructor
  · intro h
    exact ⟨(C.join_sign hi).1.mp (h.1.2 _ hi),(C.rim_le_cut hi).mp h.2⟩
  · intro h
    refine ⟨?_,(C.rim_le_cut hi).mpr h.2⟩
    rcases h.1.eq_or_lt with e|e
    · subst u; exact C.mid_on hi
    have l := C.cut_interior hi e (h.2.trans (C.exit_range hi).2.le)
    exact ⟨fun _ hj => (l.1 _ hj).le,fun _ hj => (l.2 _ hj).le⟩

#print axioms exit_strict
#print axioms chord
end FreeNet.Distributed.DividerSpine.Chain
