import ShellCells

namespace SaddleShell
noncomputable section

variable {ι : Type*} {L : ι → Side} {μ p q x y t τ : ℝ} {i j k : ι}

structure Corner (L : ι → Side) (μ : ℝ) (i j : ι) where
  x : ℝ
  y : ℝ
  different : i ≠ j
  angle : μ ≤ |(L i).det (L j)|
  first : (L i).slack x y 0 = 0
  second : (L j).slack x y 0 = 0
  margin : ∀ k, i ≠ k → j ≠ k → μ ≤ (L k).slack x y 0

structure Panel (L : ι → Side) (μ : ℝ) : Prop where
  small : μ ∈ Set.Ioo (0:ℝ) (1/100)
  bounded : ∀ i, |(L i).shift| ≤ 3*μ^10/μ
  ends : ∀ i, ∃ j k, j ≠ k ∧ Nonempty (Corner L μ i j) ∧ Nonempty (Corner L μ i k)

def OnSide (L : ι → Side) (i : ι) (x y p : ℝ) : Prop :=
  (x,y,p) ∈ cell L ∧ (L i).slack x y p = 0

def Corner.X (A : Corner L μ i j) (p : ℝ) := A.x+p*(L i).dx (L j)
def Corner.Y (A : Corner L μ i j) (p : ℝ) := A.y+p*(L i).dy (L j)

namespace Panel

theorem transported (P : Panel L μ) (A : Corner L μ i j)
    (hp : p ∈ Set.Icc (0:ℝ) 1) :
    OnSide L i (A.X p) (A.Y p) p ∧
    (L j).slack (A.X p) (A.Y p) p = 0 ∧
    ∀ k, i ≠ k → j ≠ k → μ/2 < (L k).slack (A.X p) (A.Y p) p := by
  have h0 := P.small.1
  have hd := abs_pos.mp (h0.trans_le A.angle)
  obtain ⟨hi,hj⟩ := Side.corner hd A.first A.second p
  have hk : ∀ k, i ≠ k → j ≠ k → μ/2 < (L k).slack (A.X p) (A.Y p) p :=
    fun k h1 h2 => Side.nonincident h0 A.angle (P.bounded i) (P.bounded j)
      (P.bounded k) (Side.scale_slack P.small) hp (A.margin k h1 h2)
  refine ⟨⟨⟨hp,?_⟩,hi⟩,hj,hk⟩
  intro k
  by_cases h : i = k
  · subst k
    exact hi.ge
  by_cases h' : j = k
  · subst k
    exact hj.ge
  exact le_trans (by linarith : 0 ≤ μ/2) (hk k h h').le

theorem distinct_normals (P : Panel L μ) (hne : i ≠ j) :
    (L i).a*(L j).a+(L i).b*(L j).b < 1 := by
  by_contra! h
  have ha : (L i).a = (L j).a := by
    nlinarith [(L i).unit,(L j).unit,sq_nonneg ((L i).b-(L j).b)]
  have hb : (L i).b = (L j).b := by
    nlinarith [(L i).unit,(L j).unit,sq_nonneg ((L i).a-(L j).a)]
  obtain ⟨u,v,huv,⟨A⟩,⟨B⟩⟩ := P.ends i
  obtain ⟨w,_,_,⟨C⟩,_⟩ := P.ends j
  have hc : 0 ≤ (L i).slack C.x C.y 0 := by
    by_cases hw : w = i
    · subst w
      exact C.second.ge
    exact P.small.1.le.trans (C.margin i hne.symm hw)
  have h1 := C.first
  unfold Side.slack at hc h1
  rw [ha,hb] at hc
  suffices ∀ {w}, w ≠ j → Corner L μ i w → False by
    by_cases hu : u = j
    · exact this (fun hv => huv (hu.trans hv.symm)) B
    · exact this hu A
  intro w hw D
  have h2 := D.margin j hne hw
  have h3 := D.first
  unfold Side.slack at h2 h3
  rw [ha,hb] at h3
  linarith [P.small.1]

theorem edge_exact (P : Panel L μ) (A : Corner L μ i j) (B : Corner L μ i k)
    (hne : j ≠ k) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    OnSide L i x y p ↔ ∃ u ∈ Set.Icc (0:ℝ) 1,
      x = (1-u)*A.X p+u*B.X p ∧ y = (1-u)*A.Y p+u*B.Y p := by
  obtain ⟨⟨ha,hai⟩,haj,ha'⟩ := P.transported A hp
  obtain ⟨⟨hb,hbi⟩,hbk,hb'⟩ := P.transported B hp
  have hak := ha' k B.different hne
  have hbj := hb' j A.different hne.symm
  have h1 : 0 < (L k).slack (A.X p) (A.Y p) p := by linarith [P.small.1]
  have h2 : 0 < (L j).slack (B.X p) (B.Y p) p := by linarith [P.small.1]
  have aff : ∀ (u : ℝ) (N : Side),
      N.slack ((1-u)*A.X p+u*B.X p) ((1-u)*A.Y p+u*B.Y p) p =
        (1-u)*N.slack (A.X p) (A.Y p) p+u*N.slack (B.X p) (B.Y p) p := by
    intros
    unfold Side.slack
    ring
  constructor
  · rintro ⟨⟨_,hs⟩,hi⟩
    let u := (L j).slack x y p / (L j).slack (B.X p) (B.Y p) p
    have hu : u*(L j).slack (B.X p) (B.Y p) p = (L j).slack x y p :=
      div_mul_cancel₀ _ h2.ne'
    have hx : (L i).slack x y p = (L i).slack ((1-u)*A.X p+u*B.X p)
        ((1-u)*A.Y p+u*B.Y p) p := by rw [aff,hai,hbi,hi]; ring
    have hy : (L j).slack x y p = (L j).slack ((1-u)*A.X p+u*B.X p)
        ((1-u)*A.Y p+u*B.Y p) p := by rw [aff,haj,hu]; ring
    obtain ⟨ex,ey⟩ := Side.unique (abs_pos.mp (P.small.1.trans_le A.angle)) hx hy
    refine ⟨u,⟨div_nonneg (hs j) h2.le,?_⟩,ex,ey⟩
    have hh : 0 ≤ (L k).slack x y p := hs k
    rw [ex,ey,aff,hbk,mul_zero,add_zero] at hh
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hh h1)
  · rintro ⟨u,hu,rfl,rfl⟩
    refine ⟨⟨hp,?_⟩,by rw [aff,hai,hbi]; ring⟩
    intro l
    change 0 ≤ (L l).slack _ _ p
    rw [aff]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) (ha.2 l))
      (mul_nonneg hu.1 (hb.2 l))

theorem side_contact (P : Panel L μ) (A : Corner L μ i j) (B : Corner L μ i k)
    (hne : j ≠ k) {l : ι} (hil : i ≠ l) (hi : OnSide L i x y p)
    (hl : OnSide L l x y p) :
    (l = j ∧ x = A.X p ∧ y = A.Y p) ∨ (l = k ∧ x = B.X p ∧ y = B.Y p) := by
  have hp : p ∈ Set.Icc (0:ℝ) 1 := hi.1.1
  by_cases h : l = j
  · subst l
    obtain ⟨ha,hj,_⟩ := P.transported A hp
    exact .inl ⟨rfl,Side.unique (abs_pos.mp (P.small.1.trans_le A.angle))
      (hi.2.trans ha.2.symm) (hl.2.trans hj.symm)⟩
  by_cases h' : l = k
  · subst l
    obtain ⟨hb,hk,_⟩ := P.transported B hp
    exact .inr ⟨rfl,Side.unique (abs_pos.mp (P.small.1.trans_le B.angle))
      (hi.2.trans hb.2.symm) (hl.2.trans hk.symm)⟩
  obtain ⟨u,hu,hx,hy⟩ := (P.edge_exact A B hne hp).mp hi
  have g := (P.transported A hp).2.2 l hil (Ne.symm h)
  have f := (P.transported B hp).2.2 l hil (Ne.symm h')
  have s := hl.2
  rw [hx,hy] at s
  have hm := mul_le_mul_of_nonneg_left g.le (sub_nonneg.mpr hu.2)
  have hn := mul_le_mul_of_nonneg_left f.le hu.1
  unfold Side.slack at hm hn s
  exfalso
  linarith [P.small.1]

theorem projected_contact (P : Panel L μ) (hne : i ≠ j)
    (hi : OnSide L i x y p) {z w d e : ℝ} (hj : OnSide L j z w q)
    (hA : 0 < (L i).shift) (hB : 0 < (L j).shift)
    (hg : 0 < d ∧ 0 ≤ e ∧ ((L i).shift-(L j).shift)*(e-d) ≥ 0)
    (h : push (L i).a (L i).b d p x y = push (L j).a (L j).b e q z w) :
    p = 0 ∧ q = 0 ∧ (x,y) = (z,w) := by
  have hi' := hi.2
  have hj' := hj.2
  have hij : 0 ≤ (L j).slack x y p := hi.1.2 j
  have hji : 0 ≤ (L i).slack z w q := hj.1.2 i
  unfold Side.slack at hi' hj' hij hji
  refine strip_pair (H := (L i).h) (K := (L j).h) hA hB hg.1 hg.2.1 hg.2.2
    hi.1.1.1 hj.1.1.1 (by linarith [(L i).unit]) (by linarith [(L j).unit])
    (P.distinct_normals hne) ?_ ?_ ?_ ?_ h <;> unfold excess <;> linarith

theorem opening (P : Panel L μ) (hne : i ≠ j)
    (hi : OnSide L i x y p) {z w e : ℝ} (hj : OnSide L j z w q)
    (hA : 0 < (L i).shift) (hB : 0 < (L j).shift)
    (ht : 0 < t) (hτ : τ ∈ Set.Ico (0:ℝ) 1)
    (he : e = gain (L j).shift t τ ∨ (e = 0 ∧ (L i).shift ≤ (L j).shift))
    (h : push (L i).a (L i).b (gain (L i).shift t τ) p x y =
         push (L j).a (L j).b e q z w) :
    p = 0 ∧ q = 0 ∧ (x,y) = (z,w) ∧ Nonempty (Corner L μ i j) := by
  obtain ⟨u,v,hne',⟨A⟩,⟨B⟩⟩ := P.ends i
  have hgain : 0 < gain (L i).shift t τ ∧ 0 ≤ e ∧
      ((L i).shift-(L j).shift)*(e-gain (L i).shift t τ) ≥ 0 := by
    rcases he with rfl | ⟨rfl,hle⟩
    · exact both_open hA hB ht hτ
    · exact bridge_fixed hA hle ht hτ
  obtain ⟨rfl,rfl,hxy⟩ := P.projected_contact hne hi hj hA hB hgain h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hxy
  refine ⟨rfl,rfl,rfl,?_⟩
  rcases P.side_contact A B hne' hne hi hj with ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact ⟨A⟩
  · exact ⟨B⟩

theorem corner_angle (P : Panel L μ) (A : Corner L μ i j) :
    (L i).a*(L j).a+(L i).b*(L j).b ≤ 1-μ^2/2 := by
  apply corner_cos P.small.1 A.angle
  rw [sq_abs]
  unfold Side.det
  linear_combination ((L j).a^2+(L j).b^2)*(L i).unit + (L j).unit

theorem far_support (P : Panel L μ) {l : ι} (hne : i ≠ l)
    (hfar : ¬ Nonempty (Corner L μ i l)) (hi : OnSide L i x y p) :
    μ/2 ≤ (L l).slack x y p := by
  obtain ⟨j,k,hjk,⟨A⟩,⟨B⟩⟩ := P.ends i
  have hp : p ∈ Set.Icc (0:ℝ) 1 := hi.1.1
  obtain ⟨u,hu,hx,hy⟩ := (P.edge_exact A B hjk hp).mp hi
  have g := (P.transported A hp).2.2 l hne (by rintro rfl; exact hfar ⟨A⟩)
  have f := (P.transported B hp).2.2 l hne (by rintro rfl; exact hfar ⟨B⟩)
  rw [hx,hy]
  have hm := mul_le_mul_of_nonneg_left g.le (sub_nonneg.mpr hu.2)
  have hn := mul_le_mul_of_nonneg_left f.le hu.1
  unfold Side.slack at hm hn ⊢
  linarith

theorem final_support (P : Panel L μ) (hne : i ≠ j)
    (hi : OnSide L i x y p) (ht : 0 < t) (ht' : t < μ/2)
    (hA : (L i).shift ∈ Set.Icc ((1-μ^4)*μ^10) (μ^10))
    (hB : (L j).shift ∈ Set.Icc (μ^10) ((1+μ^4)*μ^10)) :
    let Z := push (L i).a (L i).b (gain (L i).shift t 0) p x y
    excess (L j).a (L j).b (L j).h Z.1 Z.2 < spanLen (L j).shift t := by
  dsimp only
  rw [excess_push,mul_comm (L j).a,mul_comm (L j).b]
  have hp : p ∈ Set.Icc (0:ℝ) 1 := hi.1.1
  have hS := pow_pos P.small.1 10
  have ha := (mul_pos (show 0 < 1-μ^4 by linarith [quarter_power P.small]) hS).trans_le hA.1
  have hb := hS.trans_le hB.1
  have hc := P.distinct_normals hne
  have hx : 0 ≤ (L j).slack x y p := hi.1.2 j
  by_cases h : Nonempty (Corner L μ i j)
  · refine bridge_support ha (hA.2.trans hB.1) ht
      (corner_offsets P.small hS hA.1 hB (P.corner_angle h.some)) hp ?_
    unfold excess
    unfold Side.slack at hx
    linarith
  have hh := P.far_support hne h hi
  have hg := gain_pos ha ht (show (0:ℝ) ∈ Set.Ico (0:ℝ) 1 from ⟨le_rfl,zero_lt_one⟩)
  have hg' := gain_pos hb ht (show (0:ℝ) ∈ Set.Ico (0:ℝ) 1 from ⟨le_rfl,zero_lt_one⟩)
  have hle : gain (L i).shift t 0 ≤ t := by
    nlinarith [gain_eq (L i).shift t (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)]
  have hinc := mul_le_of_le_one_right (mul_nonneg hp.1 hg.le) hc.le
  have hpb := mul_le_of_le_one_left hb.le hp.2
  have hpg := mul_le_of_le_one_left hg.le hp.2
  rw [span_gain]
  unfold Side.slack at hh
  unfold excess
  linarith

end Panel
end
end SaddleShell
