import StripDefs

noncomputable section
namespace SmallLock
open SaddleShell

variable {O M U B L u b l X A : Point}

private theorem weightedH (P R Q : Point) (k : ℝ) :
    k * stripH P Q ≤ (k+1) * stripH P R + k*(k+1) * stripH R Q := by
  unfold stripH
  linarith only [sq_nonneg ((P.1-R.1) - k*(R.1-Q.1)),
    sq_nonneg ((P.2.1-R.2.1) - k*(R.2.1-Q.2.1))]

private theorem stripH_noneg (P Q : Point) : 0 ≤ stripH P Q :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem stripH_rev (P Q : Point) : stripH P Q = stripH Q P := by
  unfold stripH
  ring

private theorem upper_hinge (hM : M.2.2 = -1) (h : StripInit O M U B L)
    (r : StripRigid O M U B L u b l) :
    1/1000 < u.2.2 ∧ u.2.2 < 3/1000 ∧ stripH O u < 16 ∧
    496/1000 < stripH M u ∧ stripH M u < 69/100 := by
  have hm : stripH M u + (M.2.2-u.2.2)^2 = sqDist M U := r.mu
  rw [hM] at hm
  have ho : stripH O u + (O.2.2-u.2.2)^2 = sqDist O U := r.ou
  have hp : -3 < u.2.2 := by
    linarith only [hm, h.mhi, stripH_noneg M u, sq_nonneg ((-1-u.2.2)-2)]
  have hh : stripH O u < 16 := by
    linarith only [weightedH O M u 1, hm, h.om, h.mhi, sq_nonneg (-1-u.2.2)]
  have lo : 1/1000 < u.2.2 := by
    by_contra! hz
    have zz : (O.2.2-u.2.2)^2 < (1000000011/10000:ℝ)^2 := by
      apply sq_lt_sq' <;> linarith only [hz, hp, h.zlo, h.zhi]
    linarith only [ho, hh, h.olo, zz]
  have hi : u.2.2 < 3/1000 := by
    linarith only [ho, h.ohi, stripH_noneg O u, h.zhi,
      sq_nonneg (O.2.2-u.2.2+100000)]
  refine ⟨lo, hi, hh, ?_, ?_⟩
  · have zz : (-1-u.2.2)^2 < (1003/1000:ℝ)^2 := by
      apply sq_lt_sq' <;> linarith only [lo, hi]
    linarith only [hm, h.mlo, zz]
  · linarith only [hm, h.mhi, lo, sq_nonneg u.2.2]

private theorem strip_offset_formula (o v w : Point) :
    stripOffset o v w =
    (1-1/25000000) * sqDist w v + (1/25000000) * sqDist o w -
      (1-1/25000000) * (1/25000000) * sqDist o v := by
  unfold stripOffset sqDist
  ring

private theorem strip_offset_rigid (r : StripRigid O M U B L u b l) :
    stripOffset O u b = stripOffset O U B := by
  rw [strip_offset_formula, strip_offset_formula O U B, r.bu, r.ob, r.ou]

private theorem hinge_compare (o v w : Point) :
    stripH v w + (v.2.2-w.2.2-4/1000)^2 ≤ 2 * stripOffset o v w +
      2 * (stripH o v + (v.2.2-o.2.2-100000)^2) / 25000000^2 := by
  unfold stripH stripOffset
  linarith only [sq_nonneg (v.1 - w.1 - 2*(v.1 - o.1)/25000000),
    sq_nonneg (v.2.1 - w.2.1 - 2*(v.2.1 - o.2.1)/25000000),
    sq_nonneg (v.2.2 - w.2.2 + 4/1000 - 2*(v.2.2 - o.2.2)/25000000)]

private theorem hinge_error (hM : M.2.2 = -1) (h : StripInit O M U B L)
    (r : StripRigid O M U B L u b l) :
    stripH u b + (u.2.2-b.2.2-4/1000)^2 < 3/1000000000000 := by
  obtain ⟨lo,hi,hh,_⟩ := upper_hinge hM h r
  have zz : (u.2.2-O.2.2-100000)^2 < (1:ℝ)^2 := by
    apply sq_lt_sq' <;> linarith only [lo, hi, h.zlo, h.zhi]
  linarith only [hinge_compare O u b, strip_offset_rigid r, h.off, hh, zz]


private theorem tip_compare (u b l : Point) :
    sqDist u l + sqDist b u - sqDist b l ≤ 8/1000 * (u.2.2-l.2.2) +
      1000000 * (stripH u b + (u.2.2-b.2.2-4/1000)^2) + sqDist u l / 1000000 := by
  unfold stripH sqDist
  linarith only [sq_nonneg (1000000*(u.1-b.1)-(u.1-l.1)),
    sq_nonneg (1000000*(u.2.1-b.2.1)-(u.2.1-l.2.1)),
    sq_nonneg (1000000*(u.2.2-b.2.2-4/1000)-(u.2.2-l.2.2))]

private theorem tip_drop (hM : M.2.2 = -1) (h : StripInit O M U B L)
    (r : StripRigid O M U B L u b l) :
    101/100 < u.2.2-l.2.2 := by
  linarith only [tip_compare u b l, r.ul, r.bu, r.bl, h.proj, h.ul, hinge_error hM h r]

theorem strip_heights (hM : M.2.2 = -1) (h : StripInit O M U B L)
    (r : StripRigid O M U B L u b l) :
    0 < u.2.2 ∧ b.2.2 < 0 ∧ l.2.2 < -1 := by
  obtain ⟨lo,hi,_⟩ := upper_hinge hM h r
  refine ⟨by linarith only [lo], ?_, by linarith only [hi, tip_drop hM h r]⟩
  linarith only [hi, hinge_error hM h r, stripH_noneg u b,
    sq_nonneg (u.2.2-b.2.2-3/1000)]

private theorem strip_segment {P Q Z : Point} {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hz : Z = (1-s) • P + s • Q) : stripH P Z ≤ stripH P Q := by
  have h : stripH P Z = s^2 * stripH P Q := by
    rw [hz]
    simp only [stripH, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [h]
  exact mul_le_of_le_one_left (stripH_noneg P Q) (by nlinarith only [hs.1, hs.2])

theorem strip_bounds (hM : M.2.2 = -1) (h : StripInit O M U B L)
    (r : StripRigid O M U B L u b l) {s t : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hx : X = (1-s) • u + s • b) (ha : A = (1-t) • X + t • l) :
    (70/100:ℝ)^2 < stripH M X ∧ stripH M X < (84/100:ℝ)^2 ∧
    stripH X A < (46/100:ℝ)^2 := by
  obtain ⟨_,_,_,lo,hi⟩ := upper_hinge hM h r
  have hu : stripH u X < 3/1000000000000 := by
    linarith only [strip_segment hs hx, hinge_error hM h r, sq_nonneg (u.2.2-b.2.2-4/1000)]
  refine ⟨?_, ?_, ?_⟩
  · linarith only [lo, weightedH M X u 1000, stripH_rev X u, hu]
  · linarith only [hi, weightedH M u X 1000, hu]
  · have d : stripH u l + (u.2.2-l.2.2)^2 = sqDist U L := r.ul
    have hl : stripH u l < 2109/10000 := by
      linarith only [d, h.ul, tip_drop hM h r, sq_nonneg (u.2.2-l.2.2-101/100)]
    linarith only [strip_segment ht ha, weightedH l u X 1000, stripH_rev X l,
      stripH_rev l u, hl, hu]

end SmallLock
