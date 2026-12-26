import MountHull
import MountAxes
import KinematicBridge

noncomputable section
namespace SaddleMount.Pair
open SaddleKin

variable {p : Pair} {r i A t h k : ℝ}

theorem Small.hinge_range (S : Small r) (hi : 1 ≤ i) (hin : i ≤ 1/r)
    (ht : |t - center (1/r) (1/r^40) i| ≤ 1/2) :
    -(3:ℝ) ≤ r^40*t ∧ r^40*t ≤ -(1/2) := by
  have hr := S.pos
  have s := Bridge.scale S
  obtain ⟨hl,hu⟩ := center_bounds (npos s) (Tlarge s) hi hin
  have h1 : -(3:ℝ)/r^40 ≤ t ∧ t ≤ -(1/2:ℝ)/r^40 := by
    rw [show -(3:ℝ)/r^40 = -3*(1/r^40) by ring,
      show -(1/2:ℝ)/r^40 = -(1/2)*(1/r^40) by ring]
    constructor <;> linarith only [hl,hu,abs_le.mp ht,s.tall,s.big]
  rw [mul_comm]
  exact ⟨(div_le_iff₀ (pow_pos hr 40)).mp h1.1,(le_div_iff₀ (pow_pos hr 40)).mp h1.2⟩

theorem Small.hinge_line (S : Small r) {m : ℝ} (hm : |m| ≤ 1/r^3)
    (hi : 1 ≤ i) (hin : i ≤ 1/r) (ha : 0 ≤ A) (ha' : A ≤ 2*r^39)
    (ht : |t - center (1/r) (1/r^40) i| ≤ 1/2) :
    |line (intercept i (2*r^20*i) m (r^10)) A t| ≤ 6/r := by
  have hr := S.pos
  have ⟨h0,h1⟩ := intercept_bound (Bridge.scale S) hi hin hm
  change 0 < intercept i (2*r^20*i) m (r^10) at h0
  change intercept i (2*r^20*i) m (r^10) ≤ 2*i at h1
  obtain ⟨hl,hu⟩ := S.hinge_range hi hin ht
  have tn : t ≤ 0 := nonpos_of_mul_nonpos_right (by linarith only [hu] : r^40*t ≤ 0)
    (pow_pos hr 40)
  have low : -(6:ℝ)/r ≤ A*t := by
    rw [div_le_iff₀ hr]
    linarith only [mul_le_mul_of_nonpos_right ha' (mul_nonpos_of_nonpos_of_nonneg tn hr.le),hl]
  rw [show (6:ℝ)/r=6*(1/r) by ring,abs_le]
  rw [show -(6:ℝ)/r = -6*(1/r) by ring] at low
  unfold line
  constructor <;> linarith only [h0,h1,hi,hin,low,mul_nonpos_of_nonneg_of_nonpos ha tn]

set_option maxRecDepth 3000 in
theorem Design.hinge_support (D0 : p.Design r) {I : Band}
    (hh : |h| ≤ 2*r^18) (hk : |k| ≤ 2*r^19) (hi : |i| ≤ 1/r) (hb : |I.lo| ≤ 4)
    (ht : |r^40*t| ≤ 3) :
    r^40 * (h+k*(t-i)+p.penalty I (t-i)) < r^10/8 := by
  have hr := D0.pos
  have h1 := abs_prod (abs_of_pos (pow_pos hr 40)).le hi
  rw [show r^40*(1/r) = r^39 by field_simp] at h1
  have h2 : |r^40*(t-i)| ≤ 4 := by
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp ht,abs_le.mp h1,D0.drop 39 0]
  have h3 : r^40 * I.dist p.D (t-i) ≤ 5 := by
    have dx := mul_le_mul_of_nonneg_left
      (I.dist_le D0.scales.Dpos (t := I.lo) (x := t-i) ⟨le_rfl,I.ordered⟩) (pow_pos hr 40).le
    rw [← abs_of_pos (pow_pos hr 40),← abs_mul] at dx
    rw [abs_of_pos (pow_pos hr 40)] at dx
    have dt := abs_prod (abs_of_pos (pow_pos hr 40)).le
      (abs_prod (abs_of_pos D0.scales.Dpos).le hb)
    rw [D0.D] at dt dx ⊢
    apply dx.trans
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp h2,abs_le.mp dt,D0.drop 64 0]
  have h4 : r^40 * p.penalty I (t-i) ≤ 2*r^20 := by
    unfold Pair.penalty
    rw [D0.g,D0.L]
    split
    · linarith only [mul_le_mul_of_nonneg_left h3 (pow_pos hr 20).le,pow_pos hr 20,pow_pos hr 84]
    · linarith only [D0.drop 84 20,pow_pos hr 20]
  have h5 := abs_prod (abs_of_pos (pow_pos hr 40)).le hh
  have h6 := abs_prod hk h2
  linarith only [abs_le.mp h5,abs_le.mp h6,h4,D0.drop 58 10,D0.drop 19 10,D0.drop 20 10,
    pow_pos hr 10]

theorem Small.hinge_z (S : Small r) {x m : ℝ} (hx : |x| ≤ 6/r) (hm : |m| ≤ 1/r^3)
    (ht : r^40*t ≤ -(1/2)) : r^10/4 ≤ r^40 * (m+r^10*(x-t)) := by
  have hr := S.pos
  have h1 := abs_prod (abs_of_pos (pow_pos hr 40)).le hm
  have h2 := abs_prod (abs_of_pos (pow_pos hr 50)).le hx
  rw [show r^40*(1/r^3) = r^37 by field_simp] at h1
  rw [show r^50*(6/r) = 6*r^49 by field_simp] at h2
  linarith only [abs_le.mp h1,abs_le.mp h2,mul_le_mul_of_nonneg_left ht (pow_pos hr 10).le,
    S.drop 37 10,S.drop 49 10,pow_pos hr 10]

def hingeL (r i A t : ℝ) : SaddleKin.V :=
  leftH (1/r^3) (r^10) (intercept i (2*r^20*i) (1/r^3) (r^10)) A t

def hingeR (r i A t : ℝ) : SaddleKin.V :=
  rightH (1/r^3) (r^10) (intercept i (2*r^20*i) (-(1/r^3)) (r^10)) A t

def segmentL (r i A : ℝ) : Set (ℝ × ℝ) :=
  {v | |v.1 - center (1/r) (1/r^40) i| ≤ 1/2 ∧ v.2 = (hingeL r i A v.1).z}

def segmentR (r i A : ℝ) : Set (ℝ × ℝ) :=
  {v | |v.1 - center (1/r) (1/r^40) i| ≤ 1/2 ∧ v.2 = (hingeR r i A v.1).z}

theorem Design.hinge_left (D0 : p.Design r) (hi : 1 ≤ p.i)
    (hk : p.k = 2*r^20*p.i) (hα : p.α = slope r p.k A)
    (ha : 0 ≤ A) (ha' : A ≤ 2*r^39) (hb : |p.B.lo| ≤ 4) :
    segmentL r p.i A ⊆ p.leftBounds r := by
  rintro ⟨y,z⟩ ⟨ht,hz⟩
  change z = (hingeL r p.i A y).z at hz
  subst z
  let H := hingeL r p.i A y
  have hr := D0.pos
  have hin := (abs_le.mp D0.i).2
  have hm := (abs_of_pos (show 0 < 1/r^3 by positivity)).le
  have hx : |H.x| ≤ 6/r := D0.hinge_line hm hi hin ha ha' ht
  have den := index_pos (Bridge.scale D0.toSmall) (by linarith : 0 ≤ p.i) hin
  have hp : leftPlane p.i (2*r^20*p.i) (r^10) A H ∧ Q (1/r^3) (r^10) H = 0 :=
    (left_axis den.ne').mpr rfl
  have eq : p.x y H.z = H.x := by
    unfold x
    rw [hα,hk]
    exact hp.1.symm
  have dq : p.depthL r y H.z = 0 := by
    unfold depthL; rw [eq]; exact hp.2
  obtain ⟨hl,hu⟩ := D0.hinge_range hi hin ht
  have hs := D0.hinge_support D0.h D0.l D0.j hb
    (t := y) (abs_le.mpr ⟨hl,by linarith only [hu]⟩)
  have high : r^10/4 ≤ r^40 * H.z := D0.hinge_z hx hm hu
  refine ⟨by change |p.x y H.z| ≤ _; rw [eq]; exact hx,?_,dq.ge,dq.le.trans (by positivity)⟩
  change p.lower y ≤ H.z
  apply le_of_mul_le_mul_left _ (pow_pos hr 40)
  unfold lower
  linarith only [hs,high,pow_pos hr 10]

theorem Design.hinge_right (D0 : p.Design r) (hj : 1 ≤ p.j)
    (hk : p.l = 2*r^20*p.j) (hβ : p.β = slope r p.l A)
    (ha : 0 ≤ A) (ha' : A ≤ 2*r^39) (hb : |p.A.lo| ≤ 4) :
    segmentR r p.j A ⊆ p.rightBounds r := by
  rintro ⟨u,w⟩ ⟨ht,hw⟩
  change w = (hingeR r p.j A u).z at hw
  subst w
  let H := hingeR r p.j A u
  have hr := D0.pos
  have hin := (abs_le.mp D0.j).2
  have hm : |-(1/r^3)| ≤ 1/r^3 := by rw [abs_neg,abs_of_pos (by positivity)]
  have hx : |H.y| ≤ 6/r := D0.hinge_line hm hj hin ha ha' ht
  have den := index_pos (Bridge.scale D0.toSmall) (by linarith : 0 ≤ p.j) hin
  have hp : rightPlane p.j (2*r^20*p.j) (r^10) A H ∧ Q (1/r^3) (r^10) H = 0 :=
    (right_axis den.ne').mpr rfl
  have eq : p.v u H.z = H.y := by
    unfold v
    rw [hβ,hk]
    exact hp.1.symm
  have dq : p.depthR r u H.z = 0 := by
    unfold depthR; rw [eq]; exact hp.2
  obtain ⟨hl,hu⟩ := D0.hinge_range hj hin ht
  have hs := D0.hinge_support (h := -p.h) (by rw [abs_neg]; exact D0.h) D0.k D0.i hb
    (t := u) (abs_le.mpr ⟨hl,by linarith only [hu]⟩)
  have high := D0.hinge_z hx hm hu
  have height : H.z = 1/r^3 + r^10*(u-H.y) := rfl
  have nonpos : u ≤ 0 := nonpos_of_mul_nonpos_right
    (by linarith only [hu] : r^40*u ≤ 0) (pow_pos hr 40)
  refine ⟨by change |p.v u H.z| ≤ _; rw [eq]; exact hx,nonpos.trans (by positivity),
    ?_,dq.ge,dq.le.trans (by positivity)⟩
  change H.z ≤ p.upper u
  rw [height]
  apply le_of_mul_le_mul_left _ (pow_pos hr 40)
  unfold upper
  linarith only [hs,high,pow_pos hr 10]

#print axioms SaddleMount.Pair.Design.hinge_left
#print axioms SaddleMount.Pair.Design.hinge_right

end SaddleMount.Pair
