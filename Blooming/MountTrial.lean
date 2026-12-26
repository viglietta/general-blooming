import MountScale

noncomputable section
namespace SaddleMount.Pair

variable {p : Pair} {r m n s t y z u w : ℝ}

theorem Small.depth (S : Small r) {x i d : ℝ} (hi : |i| ≤ 1/r)
    (hx : |x-i| ≤ 10*r^26) (hy : |y| ≤ 7/r) (hz : |z| ≤ 200*r^16)
    (hd : |d| = |x-y|) : |1/r^3 + r^10*d - z - 1/r^3| ≤ r := by
  have hr := S.pos
  have h0 : 10*r^26 ≤ 1/r := by
    rw [le_div_iff₀ hr]
    linarith only [S.drop 27 0]
  have h1 : |d| ≤ 9/r := by
    rw [hd,show (9:ℝ)/r=9*(1/r) by ring]
    have h := hy.trans (show (7:ℝ)/r ≤ 7*(1/r) by apply le_of_eq; ring)
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp h,abs_le.mp hi,abs_le.mp hx,h0]
  have h2 := abs_prod (abs_of_pos (pow_pos hr 10)).le h1
  rw [show r^10*(9/r) = 9*r^9 by field_simp] at h2
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp h2,abs_le.mp hz,S.drop 9 1,S.drop 16 1,hr]

theorem Design.chart_at (D : p.Design r) (hm : |m| ≤ 3) (hn : |n| ≤ 3)
    (hs : |s| ≤ 5) (ht : |t| ≤ 5)
    (hy : |y| ≤ 7/r) (hz : |z| ≤ 200*r^16) (hu : |u| ≤ 7/r) (hw : |w| ≤ 200*r^16) :
    p.ChartAt (p.chart r m n s t) s t (10*r^26) y z u w := by
  obtain ⟨x0,v0⟩ := D.offset hy hz hu hw
  let R := p.chart r m n s t
  have lq : |p.ql R y z - 1/r^3| ≤ r :=
    D.depth D.i x0 hy hz (d := p.x y z - y) rfl
  have rq : |p.qr R u w - 1/r^3| ≤ r :=
    D.depth D.j v0 hu hw (abs_sub_comm u (p.v u w))
  obtain ⟨ha,a0,hb,hbm⟩ := D.motion D.k hm hs lq
  obtain ⟨hc,c0,he,hem⟩ := D.motion D.l hn ht rq
  rw [← D.g] at hbm hem
  rw [← D.D] at ha hc
  exact ⟨D.localized hy hz hu hw a0 c0,ha,hc,hb,hbm,he,hem⟩

theorem Small.trialH (S : Small r) {i d : ℝ} (hi : |i| ≤ 1/r)
    (hs : |s| ≤ 5) (hd : |d| ≤ 6*(10*r^26)) :
    |i + r^24*s + d - i| ≤ 6*r^24 ∧ |i + r^24*s + d| ≤ 7/r := by
  have hr := S.pos
  have h0 := abs_prod (abs_of_pos (pow_pos hr 24)).le hs
  have h1 : |i + r^24*s + d - i| ≤ 6*r^24 := by
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp hd,abs_le.mp h0,S.drop 26 24,pow_pos hr 26]
  have h2 : 6*r^24 ≤ 6/r := by
    rw [le_div_iff₀ hr]
    linarith only [S.drop 25 0]
  refine ⟨h1,?_⟩
  rw [show (7:ℝ)/r=1/r+6/r by ring]
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp h1,abs_le.mp hi,h2]

theorem Small.trialZ (S : Small r) {h k d : ℝ} (hh : |h| ≤ 2*r^18)
    (hk : |k| ≤ 2*r^19) (hs : |s| ≤ 5) (hd : |d| ≤ r^44/1000) :
    |h + k*(r^24*s) + d| ≤ 10*r^18 := by
  have hr := S.pos
  have hk' := abs_prod hk (abs_prod (abs_of_pos (pow_pos hr 24)).le hs)
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp hh,abs_le.mp hd,abs_le.mp hk',
    S.drop 43 18,S.drop 44 18,pow_pos hr 18]

theorem Design.trial (D : p.Design r) (hs : |s| ≤ 5) (ht : |t| ≤ 5)
    {d : Errors} (hd : ∀ i, |d i| ≤ p.rad (10*r^26) i) :
    |p.Y t d - p.j| ≤ 6*p.D ∧ |p.U s d - p.i| ≤ 6*p.D ∧
    |p.Y t d| ≤ 7/r ∧ |p.U s d| ≤ 7/r ∧
    |p.Z t d| ≤ 10*r^18 ∧ |p.V s d| ≤ 10*r^18 := by
  have h2 : |d 2| ≤ p.g/1000 := hd 2
  have h3 : |d 3| ≤ p.g/1000 := hd 3
  rw [D.g] at h2 h3
  obtain ⟨a,b⟩ := D.trialH D.j ht (d := d 0) (hd 0)
  obtain ⟨c,e⟩ := D.trialH D.i hs (d := d 1) (hd 1)
  simp only [Y,U,Z,V,D.D]
  rw [sub_eq_add_neg p.h,← neg_mul]
  exact ⟨a,c,b,e,D.trialZ D.h D.l ht h2,D.trialZ D.h (by rw [abs_neg]; exact D.k) hs h3⟩

theorem Design.crossing (D : p.Design r) (hm : |m| ≤ 3) (hn : |n| ≤ 3)
    (test : p.tested = true) (hs : p.A.Contains s) (ht : p.B.Contains t)
    (h5 : |s| ≤ 5) (h5' : |t| ≤ 5) :
    let R := p.chart r m n s t
    ∃ d : Errors, |p.Y t d - p.j| ≤ 6*p.D ∧ |p.U s d - p.i| ≤ 6*p.D ∧
      |p.Z t d| ≤ 10*r^18 ∧ |p.V s d| ≤ 10*r^18 ∧
      p.lower (p.Y t d) < p.Z t d ∧ p.V s d < p.upper (p.U s d) ∧
      p.Lft R (p.Y t d) (p.Z t d) = p.Rgt R (p.U s d) (p.V s d) ∧
      (p.Lft R (p.Y t d) (p.Z t d)).z = p.goal s t ∧
      ∀ d', p.correct R s t d' = d' → d' = d := by
  let R := p.chart r m n s t
  have h : 10*r^18 ≤ 200*r^16 := by
    linarith only [D.drop 18 16,pow_pos D.pos 18]
  have work : ∀ d : Errors, (∀ i, |d i| ≤ p.rad (10*r^26) i) →
      p.ChartAt R s t (10*r^26) (p.Y t d) (p.Z t d) (p.U s d) (p.V s d) := by
    intro d hd
    obtain ⟨_,_,hy,hu,hz,hw⟩ := D.trial h5 h5' hd
    exact D.chart_at hm hn h5 h5' hy (hz.trans h) hu (hw.trans h)
  obtain ⟨d,hd,hrest⟩ := Pair.crossing D.scales test hs ht work
  obtain ⟨a,b,_,_,z,w⟩ := D.trial h5 h5' (d := d) (fun i => (hd i).le)
  exact ⟨d,a,b,z,w,hrest⟩

#print axioms SaddleMount.Pair.Design.crossing

end SaddleMount.Pair
