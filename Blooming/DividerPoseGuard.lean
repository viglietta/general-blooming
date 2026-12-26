import MountClear

noncomputable section
namespace SaddleMount.Pair

variable {p : Pair} {r m n s t y z u w a b c e k q : ℝ}

structure GuardExtents (p : Pair) (r y z u w : ℝ) : Prop where
  lx : |p.x y z| ≤ 6/r
  rv : |p.v u w| ≤ 6/r
  ru : u ≤ 1/r
  hl : p.h + p.l * (y - p.j) + r^45/40 ≤ z
  hr : w ≤ p.h - p.k * (u - p.i) - r^45/40

theorem Extents.with_guard (B : p.Extents r y z u w)
    (hl : p.h + p.l * (y - p.j) + r^45/40 ≤ z)
    (hr : w ≤ p.h - p.k * (u - p.i) - r^45/40) :
    p.GuardExtents r y z u w := ⟨B.lx,B.rv,B.ru,hl,hr⟩

theorem Design.guard_bounds (D : p.Design r) (B : p.GuardExtents r y z u w)
    (F : Release r a b c e)
    (N : Near r (p.leftMove y z a b) (p.rightMove u w c e)) :
    |y| ≤ 7/r ∧ |u| ≤ 7/r ∧ |z| ≤ 200*r^16 ∧ |w| ≤ 200*r^16 := by
  let I : ℝ → Band := fun x => ⟨x/p.D,x/p.D,le_rfl⟩
  let P : Pair := {p with A := I (u-p.i), B := I (y-p.j), tested := true}
  have D' : P.Design r :=
    ⟨D.toSmall,D.D,D.L,D.i,D.j,D.h,D.k,D.l,D.α,D.β,D.lx,D.ly,D.lz,D.lz',D.rx,D.ry,D.rz⟩
  have hpen : ∀ x, P.penalty (I x) x ≤ r^45/40 := by
    intro x
    have h := Band.dist_le (I := I x) (t := x/p.D) (x := x) D.scales.Dpos
      ⟨le_rfl,le_rfl⟩
    rw [mul_div_cancel₀ _ D.scales.Dpos.ne',sub_self,abs_zero] at h
    have hd := le_antisymm h ((I x).nonneg p.D x)
    change p.L/4 * (I x).dist p.D x - p.g/32 ≤ _
    rw [hd,mul_zero]
    linarith only [D.scales.gpos,pow_pos D.pos 45]
  have B' : P.Extents r y z u w := by
    refine ⟨B.lx,B.rv,B.ru,?_,?_⟩
    · exact (add_le_add_right (hpen (y-p.j)) _).trans B.hl
    · exact B.hr.trans (sub_le_sub_left (hpen (u-p.i)) _)
  obtain ⟨hy,hu⟩ := D'.horiz B' F N
  exact ⟨hy,hu,D'.heights B' F N hy hu⟩

theorem Small.guard_drift (S : Small r) (hk : |k| ≤ 2*r^19)
    (hm : |m| ≤ 3) (hs : |s| ≤ 5) (hq : 0 ≤ q) (hq' : q ≤ 2/r^3) :
    q * drift r k m s ≤ 50*r^51 := by
  have a := (S.global_motion hk hm hs hq hq').1
  have h := abs_prod a (abs_prod (abs_of_pos (pow_pos S.pos 27)).le hs)
  rw [show q*drift r k m s = q*speed r k m s*(r^27*s)/2 by unfold drift; ring]
  linarith only [abs_le.mp h]

theorem Small.guard_plane (S : Small r) {α : ℝ}
    (ha : |α| ≤ 3*r^29) (hk : |k| ≤ 2*r^19)
    (hy : |y| ≤ 7/r) (hz : |z| ≤ 200*r^16) : |α*y + k*z| ≤ 50*r^28 := by
  have hr := S.pos
  have h1 := abs_prod ha hy
  rw [show 3*r^29*(7/r) = 21*r^28 by field_simp; ring] at h1
  exact (abs_add_le _ _).trans (by
    linarith only [h1,abs_prod hk hz,S.drop 35 28,pow_pos hr 28])

theorem Design.guard_local (D : p.Design r) (B : p.GuardExtents r y z u w)
    (F : Release r a b c e)
    (N : Near r (p.leftMove y z a b) (p.rightMove u w c e)) :
    p.Local (50*r^28) y z u w a c := by
  have hr := D.pos
  obtain ⟨hy,hu,hz,hw⟩ := D.guard_bounds B F N
  have P := D.localized hy hz hu hw F.ha F.hc
  have ha := (horizontal D.scales P F.hb F.he (N.x.trans D.eta.1) (N.y.trans D.eta.1)).1
  have h := mul_le_mul_of_nonneg_left (add_le_add F.bmax F.crude)
    (show 0 ≤ 3*r^10 by positivity)
  rw [show 3*r^10*(2/r^3+2/r^3)=12*r^7 by field_simp; ring] at h
  have lim : 30*r^26+12*r^7 ≤ 1/r := by
    rw [le_div_iff₀ hr]
    linarith only [D.drop 27 0,D.drop 8 0]
  have am : |a| ≤ 9/r := by
    rw [show (9:ℝ)/r=7/r+1/r+1/r by ring]
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp ha,h,lim,abs_le.mp hu,abs_le.mp D.i]
  constructor
  · rw [show p.x y z - p.i = p.α*y + p.k*z by unfold x; ring]
    exact D.guard_plane D.α D.k hy hz
  · rw [show p.v u w - p.j = p.β*u + (-p.l)*w by unfold v; ring]
    exact D.guard_plane D.β (by rw [abs_neg]; exact D.l) hu hw
  · have A := abs_prod D.α am
    rw [show 3*r^29*(9/r)=27*r^28 by field_simp; ring] at A
    linarith only [A,pow_pos hr 28]
  · linarith only [abs_prod D.β F.cmax,D.drop 53 28,pow_pos hr 28]

theorem Design.guard_scales (D : p.Design r) : p.Scales (50*r^28) (3*r^10) := by
  have hr := D.pos
  have C := D.scales
  have h : 50*r^28 ≤ 10*r^26 := by linarith only [D.drop 28 26,pow_pos hr 28]
  refine ⟨C.Dpos,C.Lpos,C.Lsmall,by positivity,h.trans C.Hsmall,?_,C.Wpos,C.Wsmall,
    (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans C.kH,
    (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans C.lH,C.kW,C.lW,
    D.lx,D.ly,D.lz,D.lz',D.rx,D.ry,D.rz⟩
  rw [D.g]
  linarith only [D.drop 44 28,pow_pos hr 28]

theorem Small.guard_slope (S : Small r) {d : ℝ}
    (hk : |k| ≤ 2*r^19) (hk' : |k| * (3*r^10) ≤ 1/100)
    (hd : |d| ≤ 3 * (50*r^28) + 3*r^10 * (b + e)) (hb : 0 ≤ b) (he : 0 ≤ e) :
    -(3*r^45/10000 + (b + e)/100) ≤ k * d := by
  have hm := mul_le_mul_of_nonneg_left hd (abs_nonneg k)
  have hn := mul_le_mul_of_nonneg_right hk' (add_nonneg hb he)
  have hh := mul_le_mul_of_nonneg_right hk (pow_nonneg S.pos.le 28)
  rw [← abs_mul] at hm
  linarith only [neg_le_abs (k*d),hm,hn,hh,S.drop 47 45]

theorem Design.guard_gap (D : p.Design r) (B : p.GuardExtents r y z u w)
    (P : p.Local (50*r^28) y z u w a c)
    (hb : 0 ≤ b) (he : 0 ≤ e) (em : e ≤ 50*r^51)
    (dx : |(p.leftMove y z a b).x - (p.rightMove u w c e).x| ≤ r^47)
    (dy : |(p.leftMove y z a b).y - (p.rightMove u w c e).y| ≤ r^47) :
    r^45/25 + 9*b/10 ≤ (p.leftMove y z a b).z - (p.rightMove u w c e).z := by
  have eta : r^47 ≤ 50*r^28 := by linarith only [D.drop 47 28,pow_pos D.pos 28]
  obtain ⟨hu,hy⟩ := horizontal D.guard_scales P hb he (dx.trans eta) (dy.trans eta)
  have uk := D.guard_slope D.k D.scales.kW hu hb he
  have yl := D.guard_slope D.l D.scales.lW hy hb he
  have zb := mul_le_mul_of_nonneg_right D.lz hb
  have ze := mul_le_mul_of_nonneg_right (abs_le.mp D.rz).2 he
  simp only [leftMove,rightMove]
  linarith only [B.hl,B.hr,uk,yl,zb,ze,hb,em,D.drop 51 45,pow_pos D.pos 45]

theorem Design.guard_no_near (D : p.Design r) (B : p.GuardExtents r y z u w)
    (F : Release r a b c e) (em : e ≤ 50*r^51) :
    ¬ Near r (p.leftMove y z a b) (p.rightMove u w c e) := by
  intro N
  have gap := D.guard_gap B (D.guard_local B F N) F.hb F.he em N.x N.y
  linarith only [(abs_le.mp N.z).2,gap,D.drop 47 45,pow_pos D.pos 45,F.hb]

theorem Design.guard_chart_clear (D : p.Design r) (B : p.GuardExtents r y z u w)
    (ql : 0 ≤ p.depthL r y z) (ql' : p.depthL r y z ≤ 2/r^3)
    (qr : 0 ≤ p.depthR r u w) (qr' : p.depthR r u w ≤ 2/r^3)
    (hm : |m| ≤ 3) (hn : |n| ≤ 3) (hs : |s| ≤ 5) (ht : |t| ≤ 5) :
    let R := p.chart r m n s t
    ¬ Near r (p.Lft R y z) (p.Rgt R u w) := by
  intro R
  obtain ⟨am,ha,hb,_,bm⟩ := D.global_motion D.k hm hs ql ql'
  obtain ⟨cm,hc,he,em,ec⟩ := D.global_motion D.l hn ht qr qr'
  have F : Release r (p.ql R y z*R.a) (p.ql R y z*R.b)
      (p.qr R u w*R.c) (p.qr R u w*R.e) :=
    ⟨ha,(abs_le.mp am).1,hb,bm,hc,cm,he,em,ec⟩
  exact D.guard_no_near B F (D.guard_drift D.l hn ht qr qr')

theorem Design.guard_release_clear (D : p.Design r) (B : p.GuardExtents r y z u w)
    (qr : 0 ≤ p.depthR r u w) (qr' : p.depthR r u w ≤ 2/r^3)
    (hn : |n| ≤ 3) (ht : |t| ≤ 5)
    (ha : |a| ≤ 2/r^3) (amin : -(20*r^24) ≤ a)
    (hb : 0 ≤ b) (bmax : b ≤ 2/r^3) :
    ¬ Near r (p.leftMove y z a b)
      (p.rightMove u w (p.depthR r u w * speed r p.l n t)
        (p.depthR r u w * drift r p.l n t)) := by
  obtain ⟨cm,hc,he,em,ec⟩ := D.global_motion D.l hn ht qr qr'
  have F : Release r a b (p.depthR r u w * speed r p.l n t)
      (p.depthR r u w * drift r p.l n t) :=
    ⟨ha,amin,hb,bmax,hc,cm,he,em,ec⟩
  exact D.guard_no_near B F (D.guard_drift D.l hn ht qr qr')

#print axioms SaddleMount.Pair.Design.guard_chart_clear
#print axioms SaddleMount.Pair.Design.guard_release_clear

end SaddleMount.Pair
