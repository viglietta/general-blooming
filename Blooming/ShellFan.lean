import ShellBoundary

namespace SaddleShell
noncomputable section
open Set

abbrev UnitRange := Icc (0:ℝ) 1

variable {ι : Type*} {L : ι → Side} {P Q : Point} {s t : ℝ}

def lateral (L : ι → Side) : Set Point :=
  {P | P ∈ cell L ∧ ∃ i, (L i).slack P.1 P.2.1 P.2.2 = 0}

structure Frame (L : ι → Side) where
  X : ℝ → ℝ
  Y : ℝ → ℝ
  cx : Continuous X
  cy : Continuous Y
  inside : ∀ i p, p ∈ UnitRange → 0 < (L i).slack (X p) (Y p) p
  bounded : ∀ x y, (∀ i, (L i).a*x+(L i).b*y ≤ 0) → x = 0 ∧ y = 0

namespace Frame

variable (F : Frame L)

def span (P : Point) (s : ℝ) : Point :=
  ((1-s)*F.X P.2.2+s*P.1, (1-s)*F.Y P.2.2+s*P.2.1, P.2.2)

theorem span_continuous : Continuous (fun q : Point × ℝ => F.span q.1 q.2) := by
  have hx := F.cx
  have hy := F.cy
  unfold span
  fun_prop

theorem span_one (P : Point) : F.span P 1 = P := by simp [span]

theorem span_slack (i : ι) (P : Point) (s : ℝ) :
    (L i).slack (F.span P s).1 (F.span P s).2.1 (F.span P s).2.2 =
      (1-s)*(L i).slack (F.X P.2.2) (F.Y P.2.2) P.2.2 +
        s*(L i).slack P.1 P.2.1 P.2.2 := by
  simp only [span,Side.slack]
  ring

theorem span_mem (hp : P ∈ cell L) (hs : s ∈ UnitRange) :
    F.span P s ∈ cell L := by
  refine ⟨hp.1,fun i => ?_⟩
  rw [span_slack]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) (F.inside i _ hp.1).le)
    (mul_nonneg hs.1 (hp.2 i))

theorem span_order (hp : P ∈ lateral L) (hq : Q ∈ lateral L)
    (ht : t ∈ UnitRange) (he : F.span P s = F.span Q t) : s ≤ t := by
  obtain ⟨i,hi⟩ := hp.2
  have h := F.span_slack i P s
  have hz := congrArg (fun Z : Point => Z.2.2) he
  change P.2.2 = Q.2.2 at hz
  rw [hi,mul_zero,add_zero,he,span_slack,hz] at h
  have ho := F.inside i _ hq.1.1
  have hq' := mul_nonneg ht.1 (hq.1.2 i)
  apply le_of_mul_le_mul_right _ ho
  linarith

theorem span_eq (hp : P ∈ lateral L) (hq : Q ∈ lateral L)
    (hs : s ∈ UnitRange) (ht : t ∈ UnitRange) :
    F.span P s = F.span Q t ↔ s = t ∧ P.2.2 = Q.2.2 ∧ (s = 0 ∨ P = Q) := by
  constructor
  · intro h
    obtain rfl := le_antisymm (F.span_order hp hq ht h) (F.span_order hq hp hs h.symm)
    have hz := congrArg (fun Z : Point => Z.2.2) h
    change P.2.2 = Q.2.2 at hz
    refine ⟨rfl,hz,?_⟩
    by_cases h0 : s = 0
    · exact .inl h0
    simp only [span,hz,Prod.mk.injEq,add_right_inj,and_true] at h
    exact .inr (Prod.ext (mul_left_cancel₀ h0 h.1)
      (Prod.ext (mul_left_cancel₀ h0 h.2) hz))
  · rintro ⟨rfl,hz,rfl|rfl⟩
    · simp [span,hz]
    · rfl

def value (P : Point) (i : ι) : ℝ :=
  1 - (L i).slack P.1 P.2.1 P.2.2 / (L i).slack (F.X P.2.2) (F.Y P.2.2) P.2.2

theorem span_identity (i : ι) (hp : P ∈ cell L) :
    (L i).slack P.1 P.2.1 P.2.2 =
      (1-F.value P i)*(L i).slack (F.X P.2.2) (F.Y P.2.2) P.2.2 := by
  rw [value,sub_sub_cancel,div_mul_cancel₀ _ (F.inside i _ hp.1).ne']

theorem inverse_slack (i : ι) (hp : P ∈ cell L) (hs : 0 < s) :
    s*(L i).slack (F.span P s⁻¹).1 (F.span P s⁻¹).2.1 (F.span P s⁻¹).2.2 =
    (s-F.value P i)*(L i).slack (F.X P.2.2) (F.Y P.2.2) P.2.2 := by
  rw [span_slack,mul_add,← mul_assoc,← mul_assoc,mul_one_sub,mul_inv_cancel₀ hs.ne',
    F.span_identity i hp]
  ring

theorem span_inverse (P : Point) (hs : 0 < s) : F.span (F.span P s⁻¹) s = P := by
  simp only [span]
  apply Prod.ext
  · simp only
    rw [mul_add,← mul_assoc,← mul_assoc,mul_one_sub,mul_inv_cancel₀ hs.ne']
    ring
  · apply Prod.ext
    · simp only
      rw [mul_add,← mul_assoc,← mul_assoc,mul_one_sub,mul_inv_cancel₀ hs.ne']
      ring
    · rfl

theorem span_surjective [Fintype ι] [Nonempty ι] (hp : P ∈ cell L) :
    ∃ Q ∈ lateral L, ∃ s ∈ UnitRange, F.span Q s = P := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (F.value P)
    Finset.univ_nonempty
  have hmax : ∀ j, F.value P j ≤ F.value P i := fun j => hi j (Finset.mem_univ _)
  have hle : F.value P i ≤ 1 := sub_le_self _
    (div_nonneg (hp.2 i) (F.inside i _ hp.1).le)
  by_cases hpos : 0 < F.value P i
  · let Q := F.span P (F.value P i)⁻¹
    refine ⟨Q,⟨⟨hp.1,fun j => ?_⟩,i,?_⟩,F.value P i,⟨hpos.le,hle⟩,
      F.span_inverse _ hpos⟩
    · apply nonneg_of_mul_nonneg_right _ hpos
      unfold Q
      rw [F.inverse_slack j hp hpos]
      exact mul_nonneg (sub_nonneg.mpr (hmax j)) (F.inside j _ hp.1).le
    · apply mul_left_cancel₀ hpos.ne'
      unfold Q
      rw [F.inverse_slack i hp hpos]
      ring
  · have hz := F.bounded (P.1-F.X P.2.2) (P.2.1-F.Y P.2.2) (by
      intro j
      have hh := mul_nonpos_of_nonpos_of_nonneg
        ((hmax j).trans (le_of_not_gt hpos)) (F.inside j _ hp.1).le
      have hv := F.span_identity j hp
      unfold Side.slack at hh hv
      linarith)
    have hc1 := sub_eq_zero.mp hz.1
    have hc2 := sub_eq_zero.mp hz.2
    have hh := F.bounded 1 0
    have hk : ∃ k, 0 < (L k).a := by
      by_contra! h
      exact one_ne_zero (hh (fun j => by simpa using h j)).1
    obtain ⟨k,hk⟩ := hk
    obtain ⟨l,_,hl⟩ := Finset.exists_max_image Finset.univ
      (fun j => (L j).a / (L j).slack P.1 P.2.1 P.2.2) Finset.univ_nonempty
    have hin : ∀ j, 0 < (L j).slack P.1 P.2.1 P.2.2 := fun j => by
      rw [hc1,hc2]
      exact F.inside j _ hp.1
    have hl' := (div_pos hk (hin k)).trans_le (hl k (Finset.mem_univ _))
    have ha : 0 < (L l).a := by simpa using (lt_div_iff₀ (hin l)).mp hl'
    let r := (L l).slack P.1 P.2.1 P.2.2 / (L l).a
    let Q : Point := (P.1+r,P.2.1,P.2.2)
    refine ⟨Q,⟨⟨hp.1,fun j => ?_⟩,l,?_⟩,0,⟨le_rfl,zero_le_one⟩,?_⟩
    · have h := (div_le_div_iff₀ (hin j) (hin l)).mp (hl j (Finset.mem_univ _))
      have he : (L j).a*r ≤ (L j).slack P.1 P.2.1 P.2.2 := by
        unfold r
        rw [← mul_div_assoc,div_le_iff₀ ha]
        linarith
      simp only [Q,Side.slack]
      unfold Side.slack at he
      linarith
    · have he : (L l).a*r = (L l).slack P.1 P.2.1 P.2.2 := mul_div_cancel₀ _ ha.ne'
      simp only [Q,Side.slack]
      unfold Side.slack at he
      linarith
    · simp [span,Q,← hc1,← hc2]

end Frame
end
end SaddleShell
