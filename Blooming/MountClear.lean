import MountTrial

noncomputable section
namespace SaddleMount.Pair

variable {p : Pair} {r m n s t y z u w a b c e k q : ℝ}

theorem Small.global_motion (S : Small r) (hk : |k| ≤ 2*r^19)
    (hm : |m| ≤ 3) (hs : |s| ≤ 5) (hq : 0 ≤ q) (hq' : q ≤ 2/r^3) :
    |q * speed r k m s| ≤ 20*r^24 ∧ |q * speed r k m s| ≤ 2/r^3 ∧
    0 ≤ q * drift r k m s ∧ q * drift r k m s ≤ r^44/10000 ∧
    q * drift r k m s ≤ 2/r^3 := by
  have hr := S.pos
  have hf := (S.factor_bound hk hm hs).2
  have hp : 0 < factor r k m s := by linarith
  have h := abs_prod ((abs_of_nonneg hq).le.trans hq') (abs_of_pos (pow_pos hr 27)).le
  rw [show 2/r^3*r^27=2*r^24 by field_simp] at h
  have a : |q*speed r k m s| ≤ 20*r^24 := by
    rw [speed,← mul_div_assoc, ← mul_assoc, abs_div,abs_of_pos hp,div_le_iff₀ hp]
    linarith only [abs_prod h hs,mul_le_mul_of_nonneg_left hf (pow_nonneg hr.le 24)]
  have b : q*drift r k m s ≤ r^44/10000 := by
    have h' := abs_prod a (abs_prod (abs_of_pos (pow_pos hr 27)).le hs)
    rw [show q*drift r k m s = q*speed r k m s*(r^27*s)/2 by unfold drift; ring]
    linarith only [abs_le.mp h', S.drop 51 44,pow_pos hr 51]
  refine ⟨a,a.trans ?_,?_,b,b.trans ?_⟩
  · rw [le_div_iff₀ (pow_pos hr 3)]
    linarith only [S.drop 27 0]
  · rw [show q*drift r k m s = q*(r^27*s)^2/(2*factor r k m s) by
      unfold drift speed; ring]
    positivity
  · rw [le_div_iff₀ (pow_pos hr 3)]
    linarith only [S.drop 47 0]

structure Near (r : ℝ) (a b : Vector) : Prop where
  x : |a.x-b.x| ≤ r^47
  y : |a.y-b.y| ≤ r^47
  z : |a.z-b.z| ≤ r^47

structure Extents (p : Pair) (r y z u w : ℝ) : Prop where
  lx : |p.x y z| ≤ 6/r
  rv : |p.v u w| ≤ 6/r
  ru : u ≤ 1/r
  hl : p.lower y ≤ z
  hr : w ≤ p.upper u

structure Release (r a b c e : ℝ) : Prop where
  ha : |a| ≤ 2/r^3
  amin : -(20*r^24) ≤ a
  hb : 0 ≤ b
  bmax : b ≤ 2/r^3
  hc : |c| ≤ 2/r^3
  cmax : |c| ≤ 20*r^24
  he : 0 ≤ e
  emax : e ≤ r^44/10000
  crude : e ≤ 2/r^3

theorem Design.horiz (D : p.Design r) (B : p.Extents r y z u w)
    (F : Release r a b c e)
    (N : Near r (p.leftMove y z a b) (p.rightMove u w c e)) :
    |y| ≤ 7/r ∧ |u| ≤ 7/r := by
  have hr := D.pos
  have bx := (abs_of_nonneg F.hb).le.trans F.bmax
  have ex := (abs_of_nonneg F.he).le.trans F.crude
  have lx := abs_prod D.lx bx
  have ly := abs_prod D.ly bx
  have rx := abs_prod D.rx ex
  have ry := abs_prod D.ry ex
  rw [show 3*r^10*(2/r^3) = 6*r^7 by field_simp; ring] at lx ly rx ry
  have h : 10*r^26 + 20*r^24 + 12*r^7 + r^47 ≤ 1/r := by
    rw [le_div_iff₀ hr]
    linarith only [D.drop 27 0,D.drop 25 0,D.drop 8 0,D.drop 48 0]
  have h1 : (7:ℝ)/r = 6/r+1/r := by ring
  have hx := N.x
  have hy := N.y
  simp only [leftMove,rightMove] at hx hy
  rw [h1]
  constructor
  · apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp hy,abs_le.mp B.rv,abs_le.mp F.cmax,
      abs_le.mp ly,abs_le.mp ry,abs_le.mp (D.alpha D.α F.ha),h]
  · apply abs_le.mpr
    constructor
    · linarith only [abs_le.mp hx,abs_le.mp B.lx,F.amin,
        abs_le.mp lx,abs_le.mp rx,abs_le.mp (D.alpha D.β F.hc),h]
    · linarith only [B.ru,show 0 ≤ (6:ℝ)/r by positivity]

theorem Design.penalty (D : p.Design r) (I : Band) (d : ℝ) :
    -(r^44/32) ≤ p.penalty I d := by
  unfold Pair.penalty
  rw [D.g]
  split
  · linarith only [mul_nonneg D.scales.Lpos.le (I.nonneg p.D d)]
  · linarith only [pow_pos D.pos 44]

theorem Small.tangent (S : Small r) {i : ℝ} (hk : |k| ≤ 2*r^19)
    (hi : |i| ≤ 1/r) (hy : |y| ≤ 7/r) : |k * (y-i)| ≤ 16*r^18 := by
  have hr := S.pos
  have h : |y-i| ≤ 8/r := by
    rw [show (8:ℝ)/r = 7/r+1/r by ring]
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp hi,abs_le.mp hy]
  exact (abs_prod hk h).trans (by apply le_of_eq; field_simp; ring)

theorem Design.heights (D : p.Design r) (B : p.Extents r y z u w)
    (F : Release r a b c e)
    (N : Near r (p.leftMove y z a b) (p.rightMove u w c e))
    (hy : |y| ≤ 7/r) (hu : |u| ≤ 7/r) :
    |z| ≤ 200*r^16 ∧ |w| ≤ 200*r^16 := by
  have hr := D.pos
  have hl := B.hl
  have hu' := B.hr
  have hz := N.z
  simp only [lower,upper,leftMove,rightMove] at hl hu' hz
  have zl : -(20*r^18) ≤ z := by
    linarith only [hl,abs_le.mp D.h,abs_le.mp (D.tangent D.l D.j hy),
      D.penalty p.B (y-p.j),D.drop 44 18,pow_pos hr 18]
  have wr : w ≤ 20*r^18 := by
    linarith only [hu',abs_le.mp D.h,abs_le.mp (D.tangent D.k D.i hu),
      D.penalty p.A (u-p.i),D.drop 44 18,pow_pos hr 18]
  have ka := abs_prod D.k F.ha
  have lc := abs_prod D.l F.hc
  rw [show 2*r^19*(2/r^3) = 4*r^16 by field_simp; ring] at ka lc
  have zw : z-w ≤ 10*r^16 := by
    linarith only [abs_le.mp hz,abs_le.mp ka,abs_le.mp lc,
      mul_nonneg (show 0 ≤ p.left.z by linarith [D.lz]) F.hb,
      mul_le_mul_of_nonneg_right (abs_le.mp D.rz).2 F.he,F.emax,
      D.drop 44 16,D.drop 47 16,pow_pos hr 16]
  constructor <;> apply abs_le.mpr <;> constructor <;>
    linarith only [zl,wr,zw,D.drop 18 16,pow_pos hr 16]

def depthL (p : Pair) (r y z : ℝ) := 1/r^3 + r^10*(p.x y z-y) - z
def depthR (p : Pair) (r u w : ℝ) := 1/r^3 + r^10*(u-p.v u w) - w

theorem Design.chart_clear (D : p.Design r) (B : p.Extents r y z u w)
    (ql : 0 ≤ p.depthL r y z) (ql' : p.depthL r y z ≤ 2/r^3)
    (qr : 0 ≤ p.depthR r u w) (qr' : p.depthR r u w ≤ 2/r^3)
    (hm : |m| ≤ 3) (hn : |n| ≤ 3) (hs : |s| ≤ 5) (ht : |t| ≤ 5)
    (safe : p.tested = true → 1/2 ≤ max (p.A.dist 1 s) (p.B.dist 1 t)) :
    let R := p.chart r m n s t
    ¬ Near r (p.Lft R y z) (p.Rgt R u w) := by
  intro R N
  obtain ⟨am,ha,hb,_,bm⟩ := D.global_motion D.k hm hs ql ql'
  obtain ⟨cm,hc,he,em,ec⟩ := D.global_motion D.l hn ht qr qr'
  have F : Release r (p.ql R y z*R.a) (p.ql R y z*R.b)
      (p.qr R u w*R.c) (p.qr R u w*R.e) :=
    ⟨ha,(abs_le.mp am).1,hb,bm,hc,cm,he,em,ec⟩
  obtain ⟨hy,hu⟩ := D.horiz B F N
  obtain ⟨hz,hw⟩ := D.heights B F N hy hu
  have P := D.chart_at hm hn hs ht hy hz hu hw
  obtain ⟨test,ht',hs'⟩ := necessary_signals D.scales P.loc P.hb P.he P.hem B.hl B.hr
    (N.x.trans D.eta.1) (N.y.trans D.eta.1) ((abs_le.mp N.z).2.trans D.eta.2) P.hc
  have bad := lt_of_le_of_lt (safe test) (max_lt (hs' s P.ha) ht')
  norm_num at bad

theorem Design.release_clear (D : p.Design r) (B : p.Extents r y z u w)
    (qr : 0 ≤ p.depthR r u w) (qr' : p.depthR r u w ≤ 2/r^3)
    (hn : |n| ≤ 3) (hi : p.B.hi ≤ 4)
    (ha : |a| ≤ 2/r^3) (amin : -(20*r^24) ≤ a)
    (hb : 0 ≤ b) (bmax : b ≤ 2/r^3) :
    ¬ Near r (p.leftMove y z a b)
      (p.rightMove u w (p.depthR r u w * speed r p.l n 5)
        (p.depthR r u w * drift r p.l n 5)) := by
  intro N
  obtain ⟨cm,hc,he,em,ec⟩ := D.global_motion D.l hn (s := 5) (by norm_num) qr qr'
  have F : Release r a b (p.depthR r u w * speed r p.l n 5)
      (p.depthR r u w * drift r p.l n 5) :=
    ⟨ha,amin,hb,bmax,hc,cm,he,em,ec⟩
  obtain ⟨hy,hu⟩ := D.horiz B F N
  obtain ⟨hz,hw⟩ := D.heights B F N hy hu
  have P := D.localized hy hz hu hw ha hc
  have q : |p.depthR r u w - 1/r^3| ≤ r :=
    D.depth D.j P.v0 hu hw (abs_sub_comm u (p.v u w))
  have close := (D.motion D.l hn (s := 5) (by norm_num) q).1
  rw [← D.D] at close
  rw [← D.g] at em
  obtain ⟨_,ht,_⟩ := necessary_signals D.scales P hb he em B.hl B.hr
    (N.x.trans D.eta.1) (N.y.trans D.eta.1) ((abs_le.mp N.z).2.trans D.eta.2) close
  linarith only [parked hi,ht]

#print axioms SaddleMount.Pair.Design.chart_clear
#print axioms SaddleMount.Pair.Design.release_clear

end SaddleMount.Pair
