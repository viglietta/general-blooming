import MountFixed

noncomputable section

namespace SaddleMount

structure Band where
  lo : ℝ
  hi : ℝ
  ordered : lo ≤ hi

def Band.Contains (I : Band) (t : ℝ) := I.lo ≤ t ∧ t ≤ I.hi

def Band.dist (I : Band) (D x : ℝ) := max 0 (max (D * I.lo - x) (x - D * I.hi))

theorem Band.nonneg (I : Band) (D x : ℝ) : 0 ≤ I.dist D x := le_max_left _ _

theorem Band.dist_le {I : Band} {D x t : ℝ} (hD : 0 < D) (ht : I.Contains t) :
    I.dist D x ≤ |x - D * t| := by
  apply max_le (abs_nonneg _)
  have lo := mul_le_mul_of_nonneg_left ht.1 hD.le
  have hi := mul_le_mul_of_nonneg_left ht.2 hD.le
  exact max_le (by linarith [neg_le_abs (x - D * t)]) (by linarith [le_abs_self (x - D * t)])

theorem Band.signal_close {I : Band} {D x t : ℝ} (hD : 0 < D)
    (hd : I.dist D x < 26 * D / 100) (he : |x - D * t| < D / 100) :
    I.dist 1 t < 27 / 100 := by
  obtain ⟨_, h⟩ := max_lt_iff.mp hd
  obtain ⟨l, u⟩ := max_lt_iff.mp h
  obtain ⟨a,b⟩ := abs_lt.mp he
  apply max_lt (by norm_num)
  apply max_lt
  · apply lt_of_mul_lt_mul_left _ hD.le
    linarith
  · apply lt_of_mul_lt_mul_left _ hD.le
    linarith

structure Vector where
  x : ℝ
  y : ℝ
  z : ℝ

structure Pair where
  i : ℝ
  j : ℝ
  k : ℝ
  l : ℝ
  α : ℝ
  β : ℝ
  left : Vector
  right : Vector
  h : ℝ
  L : ℝ
  D : ℝ
  A : Band
  B : Band
  tested : Bool

namespace Pair
variable (p : Pair)

def g := p.L * p.D

def x (y z : ℝ) := p.i + p.α * y + p.k * z
def v (u w : ℝ) := p.j + p.β * u - p.l * w

def penalty (I : Band) (x : ℝ) := if p.tested then
  p.L / 4 * I.dist p.D x - p.g / 32 else p.g

def lower (y : ℝ) := p.h + p.l * (y - p.j) + p.penalty p.B (y - p.j)
def upper (u : ℝ) := p.h - p.k * (u - p.i) - p.penalty p.A (u - p.i)

def leftMove (y z a b : ℝ) : Vector :=
  ⟨p.x y z + a + p.left.x * b, y - p.α * a + p.left.y * b, z - p.k * a + p.left.z * b⟩

def rightMove (u w c e : ℝ) : Vector :=
  ⟨u - p.β * c + p.right.x * e, p.v u w + c + p.right.y * e, w + p.l * c + p.right.z * e⟩

structure Scales (H W : ℝ) : Prop where
  Dpos : 0 < p.D
  Lpos : 0 < p.L
  Lsmall : p.L ≤ 1 / 10000
  Hpos : 0 < H
  Hsmall : H ≤ p.D / 1000
  gH : p.g ≤ H
  Wpos : 0 ≤ W
  Wsmall : W ≤ 1
  kH : |p.k| * H ≤ p.g / 10000
  lH : |p.l| * H ≤ p.g / 10000
  kW : |p.k| * W ≤ 1 / 100
  lW : |p.l| * W ≤ 1 / 100
  lx : |p.left.x| ≤ W
  ly : |p.left.y| ≤ W
  lz : 99 / 100 ≤ p.left.z
  lz' : p.left.z ≤ 2
  rx : |p.right.x| ≤ W
  ry : |p.right.y| ≤ W
  rz : |p.right.z| ≤ 2

variable {p} {H W y z u w a b c e s t : ℝ}

theorem Scales.gpos (C : p.Scales H W) : 0 < p.g := mul_pos C.Lpos C.Dpos

theorem Scales.gsmall (C : p.Scales H W) : p.g ≤ p.D / 10000 := by
  unfold g
  linarith [mul_le_mul_of_nonneg_right C.Lsmall C.Dpos.le]

structure Local (p : Pair) (H y z u w a c : ℝ) : Prop where
  x0 : |p.x y z - p.i| ≤ H
  v0 : |p.v u w - p.j| ≤ H
  aa : |p.α * a| ≤ H
  bc : |p.β * c| ≤ H

theorem abs_prod {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem horizontal (C : p.Scales H W) (P : p.Local H y z u w a c)
    (hb : 0 ≤ b) (he : 0 ≤ e)
    (dx : |(p.leftMove y z a b).x - (p.rightMove u w c e).x| ≤ H)
    (dy : |(p.leftMove y z a b).y - (p.rightMove u w c e).y| ≤ H) :
    |u - p.i - a| ≤ 3 * H + W * (b + e) ∧ |y - p.j - c| ≤ 3 * H + W * (b + e) := by
  simp only [leftMove,rightMove] at dx dy
  have xb := abs_le.mp (abs_prod C.lx (abs_of_nonneg hb).le)
  have ye := abs_le.mp (abs_prod C.ry (abs_of_nonneg he).le)
  have yb := abs_le.mp (abs_prod C.ly (abs_of_nonneg hb).le)
  have xe := abs_le.mp (abs_prod C.rx (abs_of_nonneg he).le)
  constructor
  · apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp dx, abs_le.mp P.x0, abs_le.mp P.bc, xb, xe]
  · apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp dy, abs_le.mp P.v0, abs_le.mp P.aa, yb, ye]

theorem slope_error {k d : ℝ} (hk : |k| * H ≤ p.g / 10000) (hk' : |k| * W ≤ 1 / 100)
    (hd : |d| ≤ 3 * H + W * (b + e)) (hb : 0 ≤ b) (he : 0 ≤ e) :
    -(3 * p.g / 10000 + (b + e) / 100) ≤ k * d := by
  have hm := mul_le_mul_of_nonneg_left hd (abs_nonneg k)
  have hn := mul_le_mul_of_nonneg_right hk' (add_nonneg hb he)
  rw [← abs_mul] at hm
  linarith [neg_le_abs (k*d)]

theorem vertical_gap (C : p.Scales H W) (P : p.Local H y z u w a c)
    (hb : 0 ≤ b) (he : 0 ≤ e) (em : e ≤ p.g / 10000)
    (hl : p.lower y ≤ z) (hr : w ≤ p.upper u)
    (dx : |(p.leftMove y z a b).x - (p.rightMove u w c e).x| ≤ H)
    (dy : |(p.leftMove y z a b).y - (p.rightMove u w c e).y| ≤ H) :
    p.penalty p.B (y - p.j) + p.penalty p.A (u - p.i) + 9 * b / 10 - p.g / 1000 ≤
      (p.leftMove y z a b).z - (p.rightMove u w c e).z := by
  obtain ⟨hu,hy⟩ := horizontal C P hb he dx dy
  have uk := slope_error C.kH C.kW hu hb he
  have yl := slope_error C.lH C.lW hy hb he
  have zb := mul_le_mul_of_nonneg_right C.lz hb
  have ze := mul_le_mul_of_nonneg_right (abs_le.mp C.rz).2 he
  simp only [lower,upper,leftMove,rightMove] at hl hr ⊢
  linarith only [hl, hr, uk, yl, zb, ze, hb, em, C.gpos]

theorem necessary (C : p.Scales H W) (P : p.Local H y z u w a c)
    (hb : 0 ≤ b) (he : 0 ≤ e) (em : e ≤ p.g / 10000)
    (hl : p.lower y ≤ z) (hr : w ≤ p.upper u)
    (dx : |(p.leftMove y z a b).x - (p.rightMove u w c e).x| ≤ H)
    (dy : |(p.leftMove y z a b).y - (p.rightMove u w c e).y| ≤ H)
    (dz : (p.leftMove y z a b).z - (p.rightMove u w c e).z ≤ p.g / 1000) :
    p.tested = true ∧ b < p.g ∧ p.A.dist p.D (u - p.i) < 26 * p.D / 100 ∧
      p.B.dist p.D (y - p.j) < 26 * p.D / 100 := by
  have gap := (vertical_gap C P hb he em hl hr dx dy).trans dz
  have test : p.tested = true := by
    by_contra h
    simp only [penalty,h,ite_false] at gap
    linarith only [gap,hb,C.gpos]
  simp only [penalty,test,ite_true] at gap
  have na := mul_nonneg C.Lpos.le (p.A.nonneg p.D (u - p.i))
  have nb := mul_nonneg C.Lpos.le (p.B.nonneg p.D (y - p.j))
  refine ⟨test, by linarith only [gap, na, nb, C.gpos], ?_, ?_⟩
  · apply lt_of_mul_lt_mul_left _ C.Lpos.le
    unfold g at gap
    linarith only [gap, nb, hb, mul_pos C.Lpos C.Dpos]
  · apply lt_of_mul_lt_mul_left _ C.Lpos.le
    unfold g at gap
    linarith only [gap, na, hb, mul_pos C.Lpos C.Dpos]

theorem necessary_signals (C : p.Scales H W) (P : p.Local H y z u w a c)
    (hb : 0 ≤ b) (he : 0 ≤ e) (em : e ≤ p.g / 10000)
    (hl : p.lower y ≤ z) (hr : w ≤ p.upper u)
    (dx : |(p.leftMove y z a b).x - (p.rightMove u w c e).x| ≤ H)
    (dy : |(p.leftMove y z a b).y - (p.rightMove u w c e).y| ≤ H)
    (dz : (p.leftMove y z a b).z - (p.rightMove u w c e).z ≤ p.g / 1000)
    (hc : |c - p.D * t| ≤ H) :
    p.tested = true ∧ p.B.dist 1 t < 27 / 100 ∧
      ∀ s, |a - p.D * s| ≤ H → p.A.dist 1 s < 27 / 100 := by
  obtain ⟨ht,bm,da,db⟩ := necessary C P hb he em hl hr dx dy dz
  obtain ⟨hu,hy⟩ := horizontal C P hb he dx dy
  have hw := mul_le_mul_of_nonneg_right C.Wsmall (add_nonneg hb he)
  have small : 3*H + W*(b+e) + H < p.D / 100 := by
    linarith only [C.Hsmall,C.gsmall,C.Dpos,em,bm,hw]
  refine ⟨ht, Band.signal_close C.Dpos db ?_, ?_⟩
  · apply abs_lt.mpr
    constructor <;> linarith only [small,abs_le.mp hc,abs_le.mp hy]
  · intro s ha
    apply Band.signal_close C.Dpos da
    apply abs_lt.mpr
    constructor <;> linarith only [small,abs_le.mp ha,abs_le.mp hu]

theorem parked {I : Band} (hi : I.hi ≤ 4) : 1 ≤ I.dist 1 5 := by
  apply le_trans _ (le_max_right _ _)
  apply le_trans _ (le_max_right _ _)
  linarith

#print axioms SaddleMount.Pair.vertical_gap
#print axioms SaddleMount.Pair.necessary_signals

end Pair
end SaddleMount
