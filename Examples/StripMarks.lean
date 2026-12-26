import StripEstimates

noncomputable section
namespace SmallLock
open SaddleShell

def stripX (U B : Point) : Point :=
  mix3 U B (U.2.2 / (U.2.2 - B.2.2))

def stripA (U B L : Point) : Point :=
  mix3 (stripX U B) L (1 / -L.2.2)

structure SideMotion (O M U B L : Point) (u b l : ℝ → Point) : Prop where
  cu : ContinuousOn u (Set.Icc (0:ℝ) 4)
  cb : ContinuousOn b (Set.Icc (0:ℝ) 4)
  cl : ContinuousOn l (Set.Icc (0:ℝ) 4)
  su : u 0 = U
  sb : b 0 = B
  sl : l 0 = L
  rigid : ∀ t ∈ Set.Icc (0:ℝ) 4, StripRigid O M U B L (u t) (b t) (l t)

structure StripMarks (M u b l : Point) : Prop where
  i : u.2.2 / (u.2.2-b.2.2) ∈ Set.Ioo (0:ℝ) 1
  j : 1 / -l.2.2 ∈ Set.Ioo (0:ℝ) 1
  x : (stripX u b).2.2 = 0
  a : (stripA u b l).2.2 = -1
  lo : (70/100:ℝ)^2 < stripH M (stripX u b)
  hi : stripH M (stripX u b) < (84/100:ℝ)^2
  near : stripH (stripX u b) (stripA u b l) < (46/100:ℝ)^2

variable {O M U B L : Point}

private theorem mix3_eq_affine (p q : Point) (s : ℝ) :
    mix3 p q s = (1-s) • p + s • q := by
  simp [mix3, Prod.ext_iff]

theorem strip_marks {u b l : Point} (hM : M.2.2 = -1) (h : StripInit O M U B L)
    (r : StripRigid O M U B L u b l) : StripMarks M u b l := by
  obtain ⟨hu,hb,hl⟩ := strip_heights hM h r
  have h1 : 0 < u.2.2-b.2.2 := by linarith
  have h2 : 0 < -l.2.2 := by linarith
  have hi : u.2.2 / (u.2.2-b.2.2) ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨div_pos hu h1, (div_lt_one h1).mpr (by linarith)⟩
  have hj : 1 / -l.2.2 ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨div_pos one_pos h2, (div_lt_one h2).mpr (by linarith)⟩
  have hx : (stripX u b).2.2 = 0 := by
    simp only [stripX, mix3]
    field_simp
    ring
  have ha : (stripA u b l).2.2 = -1 := by
    simp only [stripA, mix3, hx, mul_zero, zero_add]
    have hne : l.2.2 ≠ 0 := by linarith
    field_simp
  obtain ⟨lo,high,near⟩ := strip_bounds hM h r
    (Set.Ioo_subset_Icc_self hi) (Set.Ioo_subset_Icc_self hj)
    (show stripX u b = _ from mix3_eq_affine u b _)
    (show stripA u b l = _ from mix3_eq_affine (stripX u b) l _)
  exact ⟨hi, hj, hx, ha, lo, high, near⟩

theorem StripMarks.arc {u b l : Point} (hm : StripMarks M u b l)
    {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    ∃ i ∈ Set.Ioo (0:ℝ) 1, ∃ j ∈ Set.Ioo (0:ℝ) 1,
      mix3 (stripX u b) (stripA u b l) s = mix3 (mix3 u b i) l j := by
  refine ⟨_,hm.i,s * (1 / -l.2.2),⟨mul_pos hs.1 hm.j.1, ?_⟩,?_⟩
  · exact (mul_lt_mul_of_pos_left hm.j.2 hs.1).trans_le (by simpa using hs.2.le)
  · simp only [stripA, stripX, mix3, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> ring

variable {u b l : ℝ → Point}

private theorem strip_mix_cont {x y : ℝ → Point} {s : ℝ → ℝ}
    (hx : ContinuousOn x (Set.Icc (0:ℝ) 4)) (hy : ContinuousOn y (Set.Icc (0:ℝ) 4))
    (hs : ContinuousOn s (Set.Icc (0:ℝ) 4)) :
    ContinuousOn (fun t => mix3 (x t) (y t) (s t)) (Set.Icc (0:ℝ) 4) := by
  simp only [mix3_eq_affine]
  exact ((continuousOn_const.sub hs).smul hx).add (hs.smul hy)

theorem SideMotion.cont_marks (r : SideMotion O M U B L u b l)
    (hM : M.2.2 = -1) (h : StripInit O M U B L) :
    ContinuousOn (fun t => stripX (u t) (b t)) (Set.Icc (0:ℝ) 4) ∧
    ContinuousOn (fun t => stripA (u t) (b t) (l t)) (Set.Icc (0:ℝ) 4) := by
  have hx : ContinuousOn (fun t => stripX (u t) (b t)) (Set.Icc (0:ℝ) 4) := by
    apply strip_mix_cont r.cu r.cb
    refine r.cu.snd.snd.div (r.cu.snd.snd.sub r.cb.snd.snd) ?_
    intro t ht
    obtain ⟨hu,hb,_⟩ := strip_heights hM h (r.rigid t ht)
    exact (sub_pos.mpr (hb.trans hu)).ne'
  refine ⟨hx,?_⟩
  apply strip_mix_cont hx r.cl
  refine continuousOn_const.div r.cl.snd.snd.neg ?_
  intro t ht
  have hl := (strip_heights hM h (r.rigid t ht)).2.2
  change -(l t).2.2 ≠ 0
  linarith only [hl]

end SmallLock
