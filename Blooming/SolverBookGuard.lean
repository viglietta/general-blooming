import DividerPoseGuard

noncomputable section
namespace SaddleMount.Pair
set_option maxHeartbeats 400000

variable {p : Pair} {r m n s t y z u w a b c e k q : ℝ}

structure PreciseGuard (p : Pair) (r y z u w : ℝ) : Prop extends Extents p r y z u w where
  above : p.h + p.l * (y - p.j) + r^46 ≤ z
  below : w ≤ p.h - p.k * (u - p.i) - r^46

theorem Design.fine_local (D : p.Design r) (B : p.Extents r y z u w)
    (F : Release r a b c e)
    (N : Near r (p.leftMove y z a b) (p.rightMove u w c e)) :
    p.Local (50*r^28) y z u w a c := by
  have hr := D.pos
  obtain ⟨hy,hu⟩ := D.horiz B F N
  obtain ⟨hz,hw⟩ := D.heights B F N hy hu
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

theorem Small.fine_slope (S : Small r) {d : ℝ}
    (hk : |k| ≤ 2*r^19) (hk' : |k| * (3*r^10) ≤ 1/100)
    (hd : |d| ≤ 3 * (50*r^28) + 3*r^10 * (b + e)) (hb : 0 ≤ b) (he : 0 ≤ e) :
    -(3*r^46/10000 + (b + e)/100) ≤ k * d := by
  have hm := mul_le_mul_of_nonneg_left hd (abs_nonneg k)
  have hn := mul_le_mul_of_nonneg_right hk' (add_nonneg hb he)
  have hh := mul_le_mul_of_nonneg_right hk (pow_nonneg S.pos.le 28)
  rw [← abs_mul] at hm
  linarith only [neg_le_abs (k*d),hm,hn,hh,S.drop 47 46]

theorem Design.precise_no_near (D : p.Design r) (B : p.PreciseGuard r y z u w)
    (F : Release r a b c e) (em : e ≤ 50*r^51) :
    ¬ Near r (p.leftMove y z a b) (p.rightMove u w c e) := by
  intro N
  have P := D.fine_local B.toExtents F N
  have eta : r^47 ≤ 50*r^28 := by linarith only [D.drop 47 28,pow_pos D.pos 28]
  obtain ⟨hu,hy⟩ := horizontal D.guard_scales P F.hb F.he (N.x.trans eta) (N.y.trans eta)
  have uk := D.fine_slope D.k D.scales.kW hu F.hb F.he
  have yl := D.fine_slope D.l D.scales.lW hy F.hb F.he
  have zb := mul_le_mul_of_nonneg_right D.lz F.hb
  have ze := mul_le_mul_of_nonneg_right (abs_le.mp D.rz).2 F.he
  have nz := (abs_le.mp N.z).2
  simp only [leftMove,rightMove] at nz
  linarith only [B.above,B.below,uk,yl,zb,ze,F.hb,em,D.drop 51 46,
    nz,D.drop 47 46,pow_pos D.pos 46]

theorem Design.precise_chart_clear (D : p.Design r) (B : p.PreciseGuard r y z u w)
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
  exact D.precise_no_near B F (D.guard_drift D.l hn ht qr qr')

theorem Design.precise_release_clear (D : p.Design r) (B : p.PreciseGuard r y z u w)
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
  exact D.precise_no_near B F (D.guard_drift D.l hn ht qr qr')

#print axioms SaddleMount.Pair.Design.precise_chart_clear
#print axioms SaddleMount.Pair.Design.precise_release_clear

end SaddleMount.Pair
