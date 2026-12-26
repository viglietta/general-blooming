import LockOrder
import StripDefs

noncomputable section
namespace SmallLock
open SaddleShell

def rawU (X Y P : Point) : ℝ :=
  (Y.1-X.1)*(P.1-X.1) + (Y.2.1-X.2.1)*(P.2.1-X.2.1)

def rawV (X Y P : Point) : ℝ :=
  (Y.1-X.1)*(P.2.1-X.2.1) - (Y.2.1-X.2.1)*(P.1-X.1)

def rawChart (R S X Y A E : Point) : Chart :=
  ⟨stripH X Y, rawU X Y R, rawU X Y S, rawU X Y A, rawU X Y E,
    rawV X Y R, rawV X Y S, rawV X Y A, rawV X Y E⟩

def coordU (X Y P : Point) : ℝ := rawU X Y P / Real.sqrt (stripH X Y)

def coordV (X Y P : Point) : ℝ := rawV X Y P / Real.sqrt (stripH X Y)

def chart (R S X Y A E : Point) : Chart :=
  ⟨coordU X Y Y, coordU X Y R, coordU X Y S, coordU X Y A, coordU X Y E,
    coordV X Y R, coordV X Y S, coordV X Y A, coordV X Y E⟩

variable {R S X Y A E : Point}

private theorem proj_nonneg (P Q : Point) : 0 ≤ stripH P Q :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem proj_width (hRS : (199/100:ℝ)^2 < stripH R S)
    (hRX' : stripH R X < (84/100:ℝ)^2) (hSY' : stripH S Y < (84/100:ℝ)^2) :
    rawU X Y R < rawU X Y S := by
  have hxy := proj_nonneg X Y
  unfold rawU
  unfold stripH at *
  linarith only [hRS, hRX', hSY', hxy,
    sq_nonneg ((R.1-X.1)+(S.1-Y.1)),
    sq_nonneg ((R.2.1-X.2.1)+(S.2.1-Y.2.1))]

private theorem proj_raw_sq (X Y P Q : Point) :
    (rawU X Y P-rawU X Y Q)^2 + (rawV X Y P-rawV X Y Q)^2 =
      stripH X Y * stripH P Q := by
  unfold rawU rawV stripH
  ring

private theorem proj_pos (hRS : (199/100:ℝ)^2 < stripH R S)
    (hRX' : stripH R X < (84/100:ℝ)^2) (hSY' : stripH S Y < (84/100:ℝ)^2) :
    0 < stripH X Y := by
  apply lt_of_le_of_ne (proj_nonneg X Y)
  intro hz
  have hp := sq_pos_of_pos (sub_pos.mpr (proj_width hRS hRX' hSY'))
  have hid := proj_raw_sq X Y S R
  rw [← hz, zero_mul] at hid
  linarith only [hp, hid, sq_nonneg (rawV X Y S-rawV X Y R)]

private theorem proj_far (hRS : (199/100:ℝ)^2 < stripH R S)
    (hRX' : stripH R X < (84/100:ℝ)^2) (hSY' : stripH S Y < (84/100:ℝ)^2) :
    (70/100:ℝ)^2 < stripH Y R ∧ (70/100:ℝ)^2 < stripH S X := by
  unfold stripH at *
  constructor
  · linarith only [hRS, hSY', sq_nonneg (R.1+S.1-2*Y.1),
      sq_nonneg (R.2.1+S.2.1-2*Y.2.1)]
  · linarith only [hRS, hRX', sq_nonneg (R.1+S.1-2*X.1),
      sq_nonneg (R.2.1+S.2.1-2*X.2.1)]

private theorem proj_sq (hxy : 0 < stripH X Y) (P Q : Point) :
    (coordU X Y P-coordU X Y Q)^2 + (coordV X Y P-coordV X Y Q)^2 =
      stripH P Q := by
  unfold coordU coordV
  rw [← sub_div, ← sub_div, div_pow, div_pow, ← add_div, proj_raw_sq,
    Real.sq_sqrt hxy.le, mul_div_cancel_left₀ _ hxy.ne']

private theorem proj_X (hxy : 0 < stripH X Y) (P : Point) :
    (coordU X Y P)^2 + (coordV X Y P)^2 = stripH P X := by
  simpa [coordU, coordV, rawU, rawV] using proj_sq hxy P X

private theorem proj_Y (hxy : 0 < stripH X Y) (P : Point) :
    (coordU X Y Y-coordU X Y P)^2 + (coordV X Y P)^2 = stripH Y P := by
  have hv : coordV X Y Y = 0 := by unfold coordV rawV; ring
  simpa only [hv, zero_sub, neg_sq] using proj_sq hxy Y P

private theorem proj_inj {P Q : Point} (hxy : 0 < stripH X Y)
    (hu : coordU X Y P = coordU X Y Q) (hv : coordV X Y P = coordV X Y Q)
    (hz : P.2.2 = Q.2.2) : P = Q := by
  have hh := proj_sq hxy P Q
  rw [hu, hv, sub_self, sub_self] at hh
  apply FiniteDrawing.equal
  unfold sqDist
  rw [hz, sub_self]
  unfold stripH at hh
  linarith only [hh]

private theorem proj_ud (hxy : 0 < stripH X Y) : 0 < coordU X Y Y := by
  unfold coordU
  have hu : rawU X Y Y = stripH X Y := by unfold rawU stripH; ring
  rw [hu]
  exact div_pos hxy (Real.sqrt_pos.mpr hxy)

private theorem proj_mixU (X Y P Q : Point) (t : ℝ) :
    coordU X Y (mix3 P Q t) = (1-t)*coordU X Y P + t*coordU X Y Q := by
  simp only [coordU, rawU, mix3]
  ring

private theorem proj_mixV (X Y P Q : Point) (t : ℝ) :
    coordV X Y (mix3 P Q t) = (1-t)*coordV X Y P + t*coordV X Y Q := by
  simp only [coordV, rawV, mix3]
  ring

theorem chart_ordered (hRS : (199/100:ℝ)^2 < stripH R S)
    (hRX' : stripH R X < (84/100:ℝ)^2) (hSY' : stripH S Y < (84/100:ℝ)^2)
    (hraw : (rawChart R S X Y A E).Ordered) : (chart R S X Y A E).Ordered := by
  have hp := Real.sqrt_pos.mpr (proj_pos hRS hRX' hSY')
  rcases hraw with ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
  simp only [rawChart] at h₁ h₂ h₃ h₄ h₅ h₆ h₇
  refine ⟨div_lt_div_of_pos_right h₁ hp, div_lt_div_of_pos_right h₂ hp,
    div_lt_div_of_pos_right h₃ hp, div_lt_div_of_pos_right h₄ hp,
    div_lt_div_of_pos_right h₅ hp, ?_, ?_⟩
  · simp only [chart, coordU, coordV, ← sub_div, div_mul_div_comm]
    exact div_lt_div_of_pos_right h₆ (mul_pos hp hp)
  · simp only [chart, coordU, coordV, ← sub_div, div_mul_div_comm]
    exact div_lt_div_of_pos_right h₇ (mul_pos hp hp)

private theorem proj_avoid {P : Point} (hxy : 0 < stripH X Y)
    (zR : R.2.2 = -1) (zS : S.2.2 = -1) (zP : P.2.2 = -1)
    (avoid : ∀ t ∈ Set.Ioo (0 : ℝ) 1, P ≠ mix3 R S t)
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hu : coordU X Y P = (1-t)*coordU X Y R + t*coordU X Y S)
    (hv : coordV X Y P = (1-t)*coordV X Y R + t*coordV X Y S) : False := by
  apply avoid t ht
  apply proj_inj hxy
  · rwa [proj_mixU]
  · rwa [proj_mixV]
  · simp only [mix3, zR, zS, zP]
    ring

private theorem proj_tie (hxy : 0 < stripH X Y)
    (zX : X.2.2 = 0) (zY : Y.2.2 = 0) (zA : A.2.2 = -1) (zE : E.2.2 = -1)
    (avoid : ∀ t ∈ Set.Ioo (0 : ℝ) 1, mix3 X A t ≠ mix3 Y E t)
    (hv : coordV X Y A = coordV X Y E) : coordU X Y A ≤ coordU X Y E := by
  by_contra! he
  have hd := proj_ud hxy
  have hp := add_pos hd (sub_pos.mpr he)
  let t := coordU X Y Y / (coordU X Y Y + (coordU X Y A - coordU X Y E))
  have ht : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos hd hp, (div_lt_one hp).mpr
    (lt_add_of_pos_right _ (sub_pos.mpr he))⟩
  apply avoid t ht
  apply proj_inj hxy
  · have hx : coordU X Y X = 0 := by simp [coordU, rawU]
    rw [proj_mixU, proj_mixU, hx]
    unfold t
    field_simp
    ring
  · have hx : coordV X Y X = 0 := by simp [coordV, rawV]
    have hy : coordV X Y Y = 0 := by unfold coordV rawV; ring
    rw [proj_mixV, proj_mixV, hx, hy, hv]
  · simp [mix3, zX, zY, zA, zE]

private theorem proj_swap (P Q : Point) : stripH P Q = stripH Q P := by
  unfold stripH
  ring

theorem chart_safe (hRS : (199/100:ℝ)^2 < stripH R S)
    (hRX : (70/100:ℝ)^2 < stripH R X) (hRX' : stripH R X < (84/100:ℝ)^2)
    (hSY : (70/100:ℝ)^2 < stripH S Y) (hSY' : stripH S Y < (84/100:ℝ)^2)
    (hXA : stripH X A < (46/100:ℝ)^2) (hYE : stripH Y E < (46/100:ℝ)^2)
    (zR : R.2.2 = -1) (zS : S.2.2 = -1) (zX : X.2.2 = 0) (zY : Y.2.2 = 0)
    (zA : A.2.2 = -1) (zE : E.2.2 = -1)
    (avoidA : ∀ t ∈ Set.Ioo (0 : ℝ) 1, A ≠ mix3 R S t)
    (avoidE : ∀ t ∈ Set.Ioo (0 : ℝ) 1, E ≠ mix3 R S t)
    (avoidXY : ∀ t ∈ Set.Ioo (0 : ℝ) 1, mix3 X A t ≠ mix3 Y E t) :
    (chart R S X Y A E).Safe := by
  have hp := proj_pos hRS hRX' hSY'
  have hw := proj_width hRS hRX' hSY'
  obtain ⟨hyr, hsx⟩ := proj_far hRS hRX' hSY'
  refine ⟨proj_ud hp, div_lt_div_of_pos_right hw (Real.sqrt_pos.mpr hp),
    ?_, ?_, ?_, ?_, ?_, ?_, proj_avoid hp zR zS zA avoidA, proj_avoid hp zR zS zE avoidE,
    proj_tie hp zX zY zA zE avoidXY⟩
  · simp only [chart, proj_X hp]
    linarith only [hRX]
  · simp only [chart, proj_Y hp]
    linarith only [hSY, proj_swap S Y]
  · simp only [chart, proj_Y hp]
    linarith only [hyr]
  · simp only [chart, proj_X hp]
    linarith only [hsx]
  · simp only [chart, proj_X hp]
    linarith only [hXA, proj_swap X A]
  · simp only [chart, proj_Y hp]
    linarith only [hYE]

theorem chart_regular (R S X Y A E : ℝ → Point)
    (cR : ContinuousOn R (Set.Icc (0 : ℝ) 4)) (cS : ContinuousOn S (Set.Icc (0 : ℝ) 4))
    (cX : ContinuousOn X (Set.Icc (0 : ℝ) 4)) (cY : ContinuousOn Y (Set.Icc (0 : ℝ) 4))
    (cA : ContinuousOn A (Set.Icc (0 : ℝ) 4)) (cE : ContinuousOn E (Set.Icc (0 : ℝ) 4))
    (hRS : ∀ t ∈ Set.Icc (0 : ℝ) 4, (199/100:ℝ)^2 < stripH (R t) (S t))
    (hRX' : ∀ t ∈ Set.Icc (0 : ℝ) 4, stripH (R t) (X t) < (84/100:ℝ)^2)
    (hSY' : ∀ t ∈ Set.Icc (0 : ℝ) 4, stripH (S t) (Y t) < (84/100:ℝ)^2) :
    Chart.Regular (fun t => chart (R t) (S t) (X t) (Y t) (A t) (E t)) := by
  have hd : ContinuousOn (fun t => Real.sqrt (stripH (X t) (Y t))) (Set.Icc (0 : ℝ) 4) :=
    (((cX.fst.sub cY.fst).pow 2).add ((cX.snd.fst.sub cY.snd.fst).pow 2)).sqrt
  have hp : ∀ t ∈ Set.Icc (0 : ℝ) 4, Real.sqrt (stripH (X t) (Y t)) ≠ 0 := fun t ht =>
    (Real.sqrt_pos.mpr (proj_pos (hRS t ht) (hRX' t ht) (hSY' t ht))).ne'
  have dx := cY.fst.sub cX.fst
  have dy := cY.snd.fst.sub cX.snd.fst
  have hu (P : ℝ → Point) (cP : ContinuousOn P (Set.Icc (0 : ℝ) 4)) :
      ContinuousOn (fun t => coordU (X t) (Y t) (P t)) (Set.Icc (0 : ℝ) 4) :=
    ((dx.mul (cP.fst.sub cX.fst)).add (dy.mul (cP.snd.fst.sub cX.snd.fst))).div hd hp
  have hv (P : ℝ → Point) (cP : ContinuousOn P (Set.Icc (0 : ℝ) 4)) :
      ContinuousOn (fun t => coordV (X t) (Y t) (P t)) (Set.Icc (0 : ℝ) 4) :=
    ((dx.mul (cP.snd.fst.sub cX.snd.fst)).sub (dy.mul (cP.fst.sub cX.fst))).div hd hp
  exact ⟨hu Y cY, hu R cR, hu S cS, hu A cA, hu E cE, hv R cR, hv S cS, hv A cA, hv E cE⟩

private theorem proj_normal {P Q W Z : Point}
    (hw : sqDist W P = sqDist W Q) (hz : sqDist Z P = sqDist Z Q) :
    (P.1-Q.1)*(W.1-Z.1) + (P.2.1-Q.2.1)*(W.2.1-Z.2.1) +
      (P.2.2-Q.2.2)*(W.2.2-Z.2.2) = 0 := by
  unfold sqDist at hw hz
  linarith only [hw,hz]

private theorem proj_det {a b x y u v : ℝ} (ha : a*x+b*y = 0) (hb : a*u+b*v = 0)
    (hne : a ≠ 0 ∨ b ≠ 0) : x*v-y*u = 0 := by
  rcases hne with h | h
  · apply (mul_eq_zero.mp (show a*(x*v-y*u) = 0 from by
      linarith only [congrArg (fun z => z*v) ha, congrArg (fun z => z*y) hb])).resolve_left h
  · apply (mul_eq_zero.mp (show b*(x*v-y*u) = 0 from by
      linarith only [congrArg (fun z => z*x) hb, congrArg (fun z => z*u) ha])).resolve_left h

theorem chart_planar (zR : R.2.2 = -1) (zS : S.2.2 = -1)
    (zX : X.2.2 = 0) (zY : Y.2.2 = 0) (hPlanar : PlanarFace {R,S,X,Y}) :
    (chart R S X Y A E).vr = (chart R S X Y A E).vs := by
  obtain ⟨P, Q, hne, h⟩ := hPlanar
  have hr := h R (by simp)
  have hs := h S (by simp)
  have hx := h X (by simp)
  have hy := h Y (by simp)
  have h₁ := proj_normal hy hx
  have h₂ := proj_normal hr hs
  have h₃ := proj_normal hr hx
  simp only [zR, zS, zX, zY, sub_self, mul_zero, add_zero] at h₁ h₂ h₃
  have hn : P.1 - Q.1 ≠ 0 ∨ P.2.1 - Q.2.1 ≠ 0 := by
    by_contra! hn
    rw [hn.1, hn.2] at h₃
    exact hne (Prod.ext (sub_eq_zero.mp hn.1)
      (Prod.ext (sub_eq_zero.mp hn.2) (by linarith only [h₃])))
  have hdet := proj_det h₁ h₂ hn
  have he : rawV X Y R = rawV X Y S := by
    unfold rawV
    linarith only [hdet]
  exact congrArg (fun v => v / Real.sqrt (stripH X Y)) he

end SmallLock

