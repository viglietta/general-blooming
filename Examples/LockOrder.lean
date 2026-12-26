import FiniteDrawing

noncomputable section
namespace SmallLock

structure Chart where
  d : ℝ
  r : ℝ
  s : ℝ
  a : ℝ
  e : ℝ
  vr : ℝ
  vs : ℝ
  va : ℝ
  ve : ℝ

namespace Chart

structure Safe (p : Chart) : Prop where
  dpos : 0 < p.d
  rs : p.r < p.s
  xr : 0.70^2 < p.r^2 + p.vr^2
  ys : 0.70^2 < (p.d-p.s)^2 + p.vs^2
  yr : 0.70^2 < (p.d-p.r)^2 + p.vr^2
  xs : 0.70^2 < p.s^2 + p.vs^2
  xa : p.a^2 + p.va^2 < 0.46^2
  ye : (p.d-p.e)^2 + p.ve^2 < 0.46^2
  avoidA : ∀ t ∈ Set.Ioo (0 : ℝ) 1, p.a = (1-t)*p.r + t*p.s →
    p.va = (1-t)*p.vr + t*p.vs → False
  avoidE : ∀ t ∈ Set.Ioo (0 : ℝ) 1, p.e = (1-t)*p.r + t*p.s →
    p.ve = (1-t)*p.vr + t*p.vs → False
  tie : p.va = p.ve → p.a ≤ p.e

structure Ordered (p : Chart) : Prop where
  re : p.ve < p.vr
  ea : p.va < p.ve
  asv : p.vs < p.va
  ra : p.r < p.a
  es : p.e < p.s
  rightA : (p.s-p.r)*(p.vr-p.va) < (p.vr-p.vs)*(p.a-p.r)
  leftE : (p.vr-p.vs)*(p.e-p.r) < (p.s-p.r)*(p.vr-p.ve)

structure Regular (f : ℝ → Chart) : Prop where
  d : ContinuousOn (fun t => (f t).d) (Set.Icc (0 : ℝ) 4)
  r : ContinuousOn (fun t => (f t).r) (Set.Icc (0 : ℝ) 4)
  s : ContinuousOn (fun t => (f t).s) (Set.Icc (0 : ℝ) 4)
  a : ContinuousOn (fun t => (f t).a) (Set.Icc (0 : ℝ) 4)
  e : ContinuousOn (fun t => (f t).e) (Set.Icc (0 : ℝ) 4)
  vr : ContinuousOn (fun t => (f t).vr) (Set.Icc (0 : ℝ) 4)
  vs : ContinuousOn (fun t => (f t).vs) (Set.Icc (0 : ℝ) 4)
  va : ContinuousOn (fun t => (f t).va) (Set.Icc (0 : ℝ) 4)
  ve : ContinuousOn (fun t => (f t).ve) (Set.Icc (0 : ℝ) 4)

private def margin (p : Chart) : ℝ :=
  min (p.vr-p.ve) (min (p.ve-p.va) (min (p.va-p.vs) (min (p.a-p.r) (min (p.s-p.e)
    (min ((p.vr-p.vs)*(p.a-p.r) - (p.s-p.r)*(p.vr-p.va))
         ((p.s-p.r)*(p.vr-p.ve) - (p.vr-p.vs)*(p.e-p.r)))))))

private theorem margin_pos {p : Chart} (h : p.Ordered) : 0 < margin p := by
  simp only [margin, lt_min_iff, sub_pos]
  exact ⟨h.re, h.ea, h.asv, h.ra, h.es, h.rightA, h.leftE⟩

private theorem margin_continuous {f : ℝ → Chart} (h : Regular f) :
    ContinuousOn (fun t => margin (f t)) (Set.Icc (0 : ℝ) 4) := by
  have w := h.s.sub h.r
  have v := h.vr.sub h.vs
  exact (h.vr.sub h.ve).inf ((h.ve.sub h.va).inf ((h.va.sub h.vs).inf
    ((h.a.sub h.r).inf ((h.s.sub h.e).inf
      (((v.mul (h.a.sub h.r)).sub (w.mul (h.vr.sub h.va))).inf
       ((w.mul (h.vr.sub h.ve)).sub (v.mul (h.e.sub h.r))))))))


private theorem avoid_closed {q v r vr s vs : ℝ}
    (hr : q = r → v = vr → False) (hs : q = s → v = vs → False)
    (ho : ∀ t ∈ Set.Ioo (0 : ℝ) 1, q = (1-t)*r + t*s → v = (1-t)*vr + t*vs → False)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hu : q = (1-t)*r + t*s) (hv : v = (1-t)*vr + t*vs) : False := by
  rcases ht.1.eq_or_lt with h | h
  · subst t
    exact hr (by simpa using hu) (by simpa using hv)
  rcases ht.2.eq_or_lt with k | k
  · subst t
    exact hs (by simpa using hu) (by simpa using hv)
  exact ho t ⟨h, k⟩ hu hv

private theorem avoid_line {q v r vr s vs : ℝ}
    (ho : ∀ t ∈ Set.Icc (0 : ℝ) 1, q = (1-t)*r + t*s → v = (1-t)*vr + t*vs → False)
    (h : vs < vr) (hlo : vs ≤ v) (hhi : v ≤ vr)
    (hl : (vr-vs)*(q-r) = (s-r)*(vr-v)) : False := by
  have hpos := sub_pos.mpr h
  refine ho ((vr-v)/(vr-vs)) ⟨div_nonneg (sub_nonneg.mpr hhi) hpos.le,
    (div_le_one hpos).mpr (by linarith only [hlo])⟩ ?_ ?_
  · field_simp
    linarith only [hl]
  · field_simp
    ring

private theorem avoid_flat {q r s v : ℝ}
    (ho : ∀ t ∈ Set.Icc (0 : ℝ) 1, q = (1-t)*r + t*s → v = (1-t)*v + t*v → False)
    (h : r < s) (hlo : r ≤ q) (hhi : q ≤ s) : False := by
  have hpos := sub_pos.mpr h
  refine ho ((q-r)/(s-r)) ⟨div_nonneg (sub_nonneg.mpr hlo) hpos.le,
    (div_le_one hpos).mpr (by linarith only [hhi])⟩ ?_ ?_
  · field_simp
    ring
  · ring

private theorem side_bounds {p : Chart} (h : p.Safe) :
    p.a < 0.46 ∧ p.d - 0.46 < p.e ∧ p.va^2 < 0.46^2 ∧ p.ve^2 < 0.46^2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [h.xa, sq_nonneg p.va, sq_nonneg (p.a - 0.46)]
  · linarith only [h.ye, sq_nonneg p.ve, sq_nonneg (p.d-p.e - 0.46)]
  · linarith only [h.xa, sq_nonneg p.a]
  · linarith only [h.ye, sq_nonneg (p.d-p.e)]

private theorem corner_bound {x v : ℝ} (hx : -0.46 < x) (hy : x < 0.46)
    (hv : v^2 < 0.46^2) (hr : 0.70^2 < x^2 + v^2) : False := by
  have hpos : 0 < x + 0.46 := by linarith only [hx]
  linarith only [mul_pos hpos (sub_pos.mpr hy), hv, hr]

private theorem strict_of_nonneg {p : Chart} (h : p.Safe) (hm : 0 ≤ margin p) :
    p.Ordered := by
  simp only [margin, le_min_iff, sub_nonneg] at hm
  obtain ⟨re, ea, av, ra, es, rightA, leftE⟩ := hm
  have aa := avoid_closed (q := p.a) (v := p.va) (r := p.r) (s := p.s)
    (vr := p.vr) (vs := p.vs)
    (fun hu hv => by
      have hnear := h.xa
      rw [hu, hv] at hnear
      linarith only [hnear, h.xr])
    (fun hu hv => by
      have hnear := h.xa
      rw [hu, hv] at hnear
      linarith only [hnear, h.xs]) h.avoidA
  have ee := avoid_closed (q := p.e) (v := p.ve) (r := p.r) (s := p.s)
    (vr := p.vr) (vs := p.vs)
    (fun hu hv => by
      have hnear := h.ye
      rw [hu, hv] at hnear
      linarith only [hnear, h.yr])
    (fun hu hv => by
      have hnear := h.ye
      rw [hu, hv] at hnear
      linarith only [hnear, h.ys]) h.avoidE
  have gap : p.vs < p.vr := by
    apply lt_of_le_of_ne (av.trans (ea.trans re))
    intro flat
    have h₁ : p.va = p.ve := by linarith only [av, ea, re, flat]
    have h₂ : p.va = p.vr := by linarith only [av, ea, re, flat]
    rw [h₂, flat] at aa
    exact avoid_flat aa h.rs ra ((h.tie h₁).trans es)
  have a_side := lt_of_le_of_ne rightA (fun he =>
    avoid_line aa gap av (ea.trans re) he.symm)
  have e_side := lt_of_le_of_ne leftE (fun he =>
    avoid_line ee gap (av.trans ea) re he)
  have ra' : p.r < p.a := by
    apply lt_of_le_of_ne ra
    intro he
    linarith only [a_side, mul_nonneg (sub_nonneg.mpr h.rs.le)
      (sub_nonneg.mpr (ea.trans re)), congrArg (fun x => (p.vr-p.vs)*x) he]
  have es' : p.e < p.s := by
    apply lt_of_le_of_ne es
    intro he
    rw [he] at e_side
    linarith only [e_side, mul_nonneg (sub_nonneg.mpr h.rs.le)
      (sub_nonneg.mpr (av.trans ea))]
  have ea' : p.va < p.ve := by
    apply lt_of_le_of_ne ea
    intro he
    have huu := h.tie he
    rw [he] at a_side
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left
      (sub_le_sub_right huu p.r) (sub_nonneg.mpr gap.le))) (e_side.trans a_side)
  obtain ⟨ax, ey, ay, ex⟩ := side_bounds h
  have re' : p.ve < p.vr := by
    apply lt_of_le_of_ne re
    intro he
    rw [he, sub_self, mul_zero] at e_side
    have er : p.e < p.r := by
      by_contra! hr
      exact (not_lt_of_ge (mul_nonneg (sub_nonneg.mpr gap.le) (sub_nonneg.mpr hr))) e_side
    rw [he] at ex
    exact corner_bound (by linarith only [ey, er, h.dpos] : -0.46 < p.r)
      (ra'.trans ax) ex h.xr
  have av' : p.vs < p.va := by
    apply lt_of_le_of_ne av
    intro he
    rw [← he] at a_side
    have sa : p.s < p.a := by
      by_contra! hs
      linarith only [a_side, mul_nonneg (sub_nonneg.mpr gap.le) (sub_nonneg.mpr hs)]
    rw [← he] at ay
    exact corner_bound (by linarith only [sa, ax, h.dpos] : -0.46 < p.d-p.s)
      (by linarith only [es', ey]) ay h.ys
  exact ⟨re', ea', av', ra', es', a_side, e_side⟩

end Chart

theorem order_lock (f : ℝ → Chart) (hc : Chart.Regular f)
    (hs : ∀ t ∈ Set.Icc (0 : ℝ) 4, (f t).Safe) (hi : (f 0).Ordered) :
    (f 4).vr ≠ (f 4).vs := by
  intro he
  have h4 : (4 : ℝ) ∈ Set.Icc (0 : ℝ) 4 := by norm_num
  have hf : Chart.margin (f 4) ≤ 0 := by
    by_contra! hp
    have ho := Chart.strict_of_nonneg (hs 4 h4) hp.le
    exact (ne_of_lt (ho.asv.trans (ho.ea.trans ho.re))) he.symm
  have hit := intermediate_value_Icc' (a := (0 : ℝ)) (b := 4) (by norm_num)
    (Chart.margin_continuous hc)
  obtain ⟨t, ht, hz⟩ := hit (show (0 : ℝ) ∈ Set.Icc (Chart.margin (f 4))
    (Chart.margin (f 0)) from ⟨hf, (Chart.margin_pos hi).le⟩)
  exact (Chart.margin_pos (Chart.strict_of_nonneg (hs t ht) hz.ge)).ne hz.symm

end SmallLock

