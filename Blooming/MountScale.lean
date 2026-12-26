import MountCross

noncomputable section
namespace SaddleMount.Pair

structure Small (r : ℝ) : Prop where
  pos : 0 < r
  tiny : r ≤ 1 / 1000000

variable {r : ℝ}

theorem Small.mono (S : Small r) {i j : ℕ} (h : j ≤ i) : r^i ≤ r^j :=
  pow_le_pow_of_le_one S.pos.le (by linarith [S.tiny]) h

theorem Small.drop (S : Small r) (i j : ℕ) (h : j < i := by decide) :
    1000000 * r^i ≤ r^j := by
  have hi := S.mono (i := i) (j := j+1) h
  have hj := mul_le_mul_of_nonneg_right S.tiny (pow_nonneg S.pos.le j)
  rw [pow_succ] at hi
  linarith

structure Design (p : Pair) (r : ℝ) : Prop extends Small r where
  D : p.D = r^24
  L : p.L = r^20
  i : |p.i| ≤ 1/r
  j : |p.j| ≤ 1/r
  h : |p.h| ≤ 2*r^18
  k : |p.k| ≤ 2*r^19
  l : |p.l| ≤ 2*r^19
  α : |p.α| ≤ 3*r^29
  β : |p.β| ≤ 3*r^29
  lx : |p.left.x| ≤ 3*r^10
  ly : |p.left.y| ≤ 3*r^10
  lz : 99/100 ≤ p.left.z
  lz' : p.left.z ≤ 2
  rx : |p.right.x| ≤ 3*r^10
  ry : |p.right.y| ≤ 3*r^10
  rz : |p.right.z| ≤ 2

variable {p : Pair} {R : Pose} {s t y z u w a c : ℝ}

theorem Design.g (D : p.Design r) : p.g = r^44 := by rw [Pair.g,D.L,D.D]; ring

theorem Design.scales (D : p.Design r) : p.Scales (10*r^26) (3*r^10) := by
  have hr := D.pos
  have S := D.toSmall
  refine ⟨by rw [D.D]; positivity,by rw [D.L]; positivity,?_,by positivity,?_,?_,
    by positivity,?_,?_,?_,?_,?_,D.lx,D.ly,D.lz,D.lz',D.rx,D.ry,D.rz⟩
  · rw [D.L]
    linarith only [S.drop 20 0]
  · rw [D.D]
    linarith only [S.drop 26 24,pow_pos hr 26]
  · rw [D.g]
    linarith only [S.drop 44 26,pow_pos hr 44]
  · linarith only [S.drop 10 0]
  · rw [D.g]
    linarith only [S.drop 45 44,pow_pos hr 45,
      mul_le_mul_of_nonneg_right D.k (pow_nonneg hr.le 26)]
  · rw [D.g]
    linarith only [S.drop 45 44,pow_pos hr 45,
      mul_le_mul_of_nonneg_right D.l (pow_nonneg hr.le 26)]
  · linarith only [S.drop 29 0,mul_le_mul_of_nonneg_right D.k (pow_nonneg hr.le 10)]
  · linarith only [S.drop 29 0,mul_le_mul_of_nonneg_right D.l (pow_nonneg hr.le 10)]

theorem Design.eta (D : p.Design r) : r^47 ≤ 10*r^26 ∧ r^47 ≤ p.g/1000 := by
  rw [D.g]
  constructor
  · linarith only [D.drop 47 26,pow_pos D.pos 47]
  · linarith only [D.drop 47 44,pow_pos D.pos 47]

theorem Small.plane (S : Small r) {α k : ℝ} (ha : |α| ≤ 3*r^29) (hk : |k| ≤ 2*r^19)
    (hy : |y| ≤ 7/r) (hz : |z| ≤ 200*r^16) : |α*y + k*z| ≤ 10*r^26 := by
  have hr := S.pos
  have h1 := abs_prod ha hy
  rw [show 3*r^29*(7/r) = 21*r^28 by field_simp; ring] at h1
  have h2 := abs_prod hk hz
  exact (abs_add_le _ _).trans (by linarith only [h1,h2,S.drop 28 26,S.drop 35 26,pow_pos hr 26])

theorem Small.alpha (S : Small r) {α : ℝ} (ha : |α| ≤ 3*r^29)
    (hx : |a| ≤ 2/r^3) : |α*a| ≤ 10*r^26 := by
  have hr := S.pos
  have h := abs_prod ha hx
  rw [show 3*r^29*(2/r^3) = 6*r^26 by field_simp; ring] at h
  linarith only [h,pow_pos hr 26]

theorem Design.offset (D : p.Design r)
    (hy : |y| ≤ 7/r) (hz : |z| ≤ 200*r^16) (hu : |u| ≤ 7/r) (hw : |w| ≤ 200*r^16) :
    |p.x y z - p.i| ≤ 10*r^26 ∧ |p.v u w - p.j| ≤ 10*r^26 := by
  constructor
  · rw [show p.x y z - p.i = p.α*y + p.k*z by unfold x; ring]
    exact D.plane D.α D.k hy hz
  · rw [show p.v u w - p.j = p.β*u + (-p.l)*w by unfold v; ring]
    exact D.plane D.β (by rw [abs_neg]; exact D.l) hu hw

theorem Design.localized (D : p.Design r)
    (hy : |y| ≤ 7/r) (hz : |z| ≤ 200*r^16) (hu : |u| ≤ 7/r) (hw : |w| ≤ 200*r^16)
    (ha : |a| ≤ 2/r^3) (hc : |c| ≤ 2/r^3) : p.Local (10*r^26) y z u w a c := by
  obtain ⟨x0,v0⟩ := D.offset hy hz hu hw
  exact ⟨x0,v0,D.alpha D.α ha,D.alpha D.β hc⟩

def factor (r k axis s : ℝ) := (1-k*r^10)*(1+axis*(r^27*s/2)^2)
def speed (r k axis s : ℝ) := r^27*s / factor r k axis s
def drift (r k axis s : ℝ) := speed r k axis s * (r^27*s/2)

def chart (p : Pair) (r m n s t : ℝ) : Pose :=
  ⟨1/r^3,r^10,speed r p.k m s,drift r p.k m s,speed r p.l n t,drift r p.l n t⟩

variable {k m n q : ℝ}

theorem Small.factor_bound (S : Small r) (hk : |k| ≤ 2*r^19)
    (hm : |m| ≤ 3) (hs : |s| ≤ 5) :
    |factor r k m s - 1| ≤ 4*r^4 ∧ 1/2 ≤ factor r k m s := by
  have hr := S.pos
  have h1 : |k*r^10| ≤ r^4 := by
    rw [abs_mul,abs_of_pos (pow_pos hr _)]
    linarith only [mul_le_mul_of_nonneg_right hk (pow_nonneg hr.le 10),
      S.drop 29 4,pow_pos hr 29]
  have h2 : |m*(r^27*s/2)^2| ≤ r^4 := by
    have a := abs_prod (abs_of_pos (pow_pos hr 27)).le hs
    have b := abs_prod a a
    have c := abs_prod hm b
    rw [show m*(r^27*s/2)^2 = m*(r^27*s*(r^27*s))/4 by ring,
      abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    linarith only [c,S.drop 54 4,pow_pos hr 54]
  have h3 := abs_prod h1 h2
  have hf : |factor r k m s - 1| ≤ 4*r^4 := by
    unfold Pair.factor
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp h1,abs_le.mp h2,abs_le.mp h3,
      S.drop 8 4,pow_pos hr 8]
  exact ⟨hf,by linarith only [abs_le.mp hf,S.drop 4 0]⟩

theorem Small.motion (S : Small r) (hk : |k| ≤ 2*r^19)
    (hm : |m| ≤ 3) (hs : |s| ≤ 5) (hq : |q - 1/r^3| ≤ r) :
    |q * speed r k m s - r^24*s| ≤ 10*r^26 ∧ |q * speed r k m s| ≤ 2/r^3 ∧
    0 ≤ q * drift r k m s ∧ q * drift r k m s ≤ r^44/10000 := by
  have hr := S.pos
  obtain ⟨hf,hf'⟩ := S.factor_bound hk hm hs
  have hp : 0 < factor r k m s := by linarith
  have h0 : |q*r^3-1| ≤ r^4 := by
    have h := abs_prod hq (abs_of_pos (pow_pos hr 3)).le
    rw [show (q - 1/r^3)*r^3 = q*r^3 - 1 by field_simp] at h
    exact h.trans (by apply le_of_eq; ring)
  have h1 : |q*r^3-factor r k m s| ≤ 5*r^4 := by
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp hf,abs_le.mp h0]
  have h2 := abs_prod (abs_of_pos (pow_pos hr 24)).le hs
  have h3 := abs_prod h2 h1
  have err : |q*speed r k m s - r^24*s| ≤ 10*r^26 := by
    rw [show q*speed r k m s - r^24*s =
        r^24*s*(q*r^3-factor r k m s) / factor r k m s by
          unfold speed; field_simp,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    linarith only [h3,S.drop 28 26,pow_pos hr 28,
      mul_le_mul_of_nonneg_left hf' (pow_nonneg hr.le 26)]
  have a : |q*speed r k m s| ≤ 6*r^24 := by
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp err,abs_le.mp h2,S.drop 26 24,pow_pos hr 26]
  refine ⟨err,a.trans ?_,?_,?_⟩
  · rw [le_div_iff₀ (by positivity : 0 < r^3)]
    linarith only [S.drop 27 0]
  · have hq' : 0 ≤ q := by
      apply nonneg_of_mul_nonneg_left _ (pow_pos hr 3)
      linarith only [abs_le.mp h0,S.drop 4 0]
    rw [show q*drift r k m s = q*(r^27*s)^2/(2*factor r k m s) by
      unfold drift speed; ring]
    positivity
  · have h := abs_prod a (abs_prod (abs_of_pos (pow_pos hr 27)).le hs)
    rw [show q*drift r k m s = q*speed r k m s*(r^27*s)/2 by unfold drift; ring]
    linarith only [abs_le.mp h, S.drop 51 44,pow_pos hr 51]

#print axioms SaddleMount.Pair.Small.motion

end SaddleMount.Pair
