import GuardChord
import MountTrial

noncomputable section
namespace SaddleMount.DividerPose
open SaddleKin
open Pair (abs_prod)

variable {r i j A B s t x y z h k q v : ℝ}

def slope (r i : ℝ) := 2*r^20*i
def level (r i j : ℝ) := r^20*(j^2-i^2)
def goal (r i j s t : ℝ) := level r i j + slope r j*(r^24*t) - slope r i*(r^24*s)
def leftRef (r i A y z : ℝ) : V :=
  ⟨i+alpha (slope r i) (r^10) A*y + slope r i*z,y,z⟩
def rightRef (r j B x z : ℝ) : V :=
  ⟨x,j+alpha (slope r j) (r^10) B*x - slope r j*z,z⟩

def leftLocal (r i A s y z : ℝ) :=
  turn (leftD (r^10) A)
    (leftH (1/r^3) (r^10) (intercept i (slope r i) (1/r^3) (r^10)) A 0)
    (r^27*s/2) (leftRef r i A y z)

def rightLocal (r j B t x z : ℝ) :=
  turn (rightD (r^10) B)
    (rightH (1/r^3) (r^10) (intercept j (slope r j) (-(1/r^3)) (r^10)) B 0)
    (r^27*t/2) (rightRef r j B x z)

structure Site (r i A s : ℝ) : Prop extends Pair.Small r where
  station : |i| ≤ 1/(1000*r)
  direction : |A| ≤ 2*r^39
  signal : |s| ≤ 4

theorem Site.index (C : Site r i A s) : |i| ≤ 1/r := by
  have hr := C.pos
  apply C.station.trans
  rw [div_le_div_iff₀ (by positivity) hr]
  linarith only [hr]

theorem Site.tilt (C : Site r i A s) : |slope r i| ≤ 2*r^19 :=
  GuardChord.tangent_bound C.toSmall C.index

theorem Site.height (C : Site r i A s) (D' : Site r j B t) :
    |level r i j| ≤ 2*r^18 := GuardChord.saddle_bound C.toSmall C.index D'.index

theorem Site.den (C : Site r i A s) :
    1/2 ≤ D (slope r i) (r^10) ∧ |1-D (slope r i) (r^10)| ≤ 2*r^29 := by
  have e := abs_prod C.tilt (abs_of_pos (pow_pos C.pos 10)).le
  unfold D
  constructor
  · linarith only [C.drop 29 0,abs_le.mp e]
  · rw [sub_sub_cancel]
    linarith only [e]

theorem Site.alpha_bound (C : Site r i A s) :
    |alpha (slope r i) (r^10) A| ≤ 3*r^29 := by
  have d : |D (slope r i) (r^10)| ≤ 2 := by
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp C.den.2,C.drop 29 0]
  unfold alpha
  apply (abs_add_le _ _).trans
  linarith only [abs_prod d C.direction,abs_prod C.tilt (abs_of_pos (pow_pos C.pos 10)).le,
    C.drop 39 29,pow_pos C.pos 39]

theorem Site.trial_h (C : Site r i A s) (e : |x| ≤ 1) :
    |i+r^24*s+r^28*x-i| ≤ 6*r^24 ∧ |i+r^24*s+r^28*x| ≤ 1/(500*r) := by
  have hr := C.pos
  have a := abs_prod (abs_of_pos (pow_pos hr 24)).le C.signal
  have b := abs_prod (abs_of_pos (pow_pos hr 28)).le e
  have c : 6*r^24 ≤ 1/(1000*r) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [C.drop 25 0,pow_pos hr 25]
  have d : 1/(500*r) = 2*(1/(1000*r)) := by field_simp; norm_num
  rw [d]
  constructor <;> apply abs_le.mpr <;> constructor <;>
    linarith only [abs_le.mp a,abs_le.mp b,abs_le.mp C.station,c,C.drop 28 24,pow_pos hr 28]

theorem trial_v (hr : Pair.Small r) (hh : |h| ≤ 2*r^18)
    (hk : |k| ≤ 2*r^19) (hs : |s| ≤ 4) (e : |z| ≤ 1) :
    |h+k*(r^24*s)+r^44*z| ≤ 10*r^18 := by
  have a := abs_prod hk (abs_prod (abs_of_pos (pow_pos hr.pos 24)).le hs)
  have b := abs_prod (abs_of_pos (pow_pos hr.pos 44)).le e
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp hh,abs_le.mp a,abs_le.mp b,
    hr.drop 43 18,hr.drop 44 18,pow_pos hr.pos 18]

theorem Site.offset (C : Site r i A s) (hy : |y| ≤ 1/(500*r)) (hz : |z| ≤ 10*r^18) :
    |alpha (slope r i) (r^10) A*y| + |slope r i*z| ≤ r^28/125 := by
  have hr := C.pos
  have a := abs_prod C.alpha_bound hy
  rw [show 3*r^29*(1/(500*r)) = 3*r^28/500 by field_simp] at a
  linarith only [a,abs_prod C.tilt hz,C.drop 37 28,pow_pos hr 37]

theorem Site.q_error (C : Site r i A s)
    (hx : |x-i| ≤ r^28/125) (hy : |y| ≤ 1/(500*r)) (hz : |z| ≤ 10*r^18)
    (hd : |v| = |x-y|) :
    |(1/r^3+r^10*v-z)/D (slope r i) (r^10) - 1/r^3| ≤ 20*r^9 := by
  have hr := C.pos
  have lim : r^28/125 ≤ 1/r := by
    rw [le_div_iff₀ hr]
    linarith only [C.drop 29 0]
  have yb : |y| ≤ 1/r := by
    apply hy.trans
    rw [div_le_div_iff₀ (by positivity) hr]
    linarith only [hr]
  have vb : |v| ≤ 3/r := by
    rw [hd,show 3/r = 3*(1/r) by ring]
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp (hx.trans lim),abs_le.mp C.index,abs_le.mp yb]
  have a := abs_prod (abs_of_pos (pow_pos hr 10)).le vb
  rw [show r^10*(3/r) = 3*r^9 by field_simp] at a
  have b := abs_prod (abs_of_pos (by positivity : 0 < 1/r^3)).le C.den.2
  rw [show 1/r^3*(2*r^29) = 2*r^26 by field_simp] at b
  have p : 0 < D (slope r i) (r^10) := by linarith only [C.den.1]
  have f := mul_le_mul_of_nonneg_right C.den.1 (pow_pos hr 9).le
  apply abs_le.mpr
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ p]
    linarith only [abs_le.mp a,abs_le.mp b,abs_le.mp hz,f,C.drop 18 9,C.drop 26 9,pow_pos hr 9]
  · rw [sub_le_iff_le_add,div_le_iff₀ p]
    linarith only [abs_le.mp a,abs_le.mp b,abs_le.mp hz,f,C.drop 18 9,C.drop 26 9,pow_pos hr 9]

theorem chart_error {d : V} (S : Pair.Small r) (hs : |s| ≤ 4)
    (hd : sq d ≤ 3) (hq : |q - 1/r^3| ≤ 20*r^9) :
    |q*U d (r^27*s/2) - r^24*s| ≤ 100*r^36 ∧
    |q*SaddleKin.B d (r^27*s/2)| ≤ 16*r^51 := by
  have hr := S.pos
  let v := r^27*s/2
  have hv : |v| ≤ 2*r^27 := by
    unfold v
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [abs_prod (abs_of_pos (pow_pos hr 27)).le hs]
  have small : 20*r^9 ≤ 1/r^3 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [S.drop 12 0]
  have q' : |q| ≤ 2/r^3 := by
    rw [show 2/r^3 = 2*(1/r^3) by ring]
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp hq,small,pow_pos hr 9]
  have v' : |v^2| ≤ 4*r^54 := by
    rw [_root_.sq]
    linarith only [abs_prod hv hv]
  have m := abs_prod (show |sq d| ≤ 3 by rw [abs_of_nonneg (sq_nn d)]; exact hd) v'
  have e := abs_prod (abs_prod (abs_of_pos (pow_pos hr 24)).le hs) m
  have den : 1 ≤ 1+sq d*v^2 := le_add_of_nonneg_right (mul_nonneg (sq_nn d) (sq_nonneg v))
  have de : 0 < 1+sq d*v^2 := chart_pos d v
  have a := abs_prod hq hv
  have mul : (1/r^3)*v = r^24*s/2 := by unfold v; field_simp
  constructor
  · change |q*(2*v/(1+sq d*v^2)) - r^24*s| ≤ 100*r^36
    rw [← mul_div_assoc]
    apply abs_le.mpr
    have f := mul_le_mul_of_nonneg_right den (pow_pos hr 36).le
    constructor
    · rw [le_sub_iff_add_le,le_div_iff₀ de]
      linarith only [abs_le.mp a,abs_le.mp e,mul,f,S.drop 78 36,pow_pos hr 36]
    · rw [sub_le_iff_le_add,div_le_iff₀ de]
      linarith only [abs_le.mp a,abs_le.mp e,mul,f,S.drop 78 36,pow_pos hr 36]
  · change |q*(2*v^2/(1+sq d*v^2))| ≤ 16*r^51
    rw [← mul_div_assoc,abs_div,abs_of_pos de,div_le_iff₀ de]
    have b := abs_prod q' v'
    rw [show 2/r^3*(4*r^54) = 8*r^51 by field_simp; norm_num] at b
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp b,mul_le_mul_of_nonneg_right den (pow_pos hr 51).le]

structure UnitBox (d : V) : Prop where
  x : |d.x| ≤ 1
  y : |d.y| ≤ 1
  z : |d.z| ≤ 1

theorem UnitBox.length {d : V} (h : UnitBox d) : sq d ≤ 3 := by
  unfold SaddleKin.sq dot
  linarith only [abs_le.mp (abs_prod h.x h.x),abs_le.mp (abs_prod h.y h.y),
    abs_le.mp (abs_prod h.z h.z)]

theorem UnitBox.product {d N : V} (h : UnitBox d) (e : UnitBox N) :
    |(cross d N).x| ≤ 2 ∧ |(cross d N).y| ≤ 2 ∧ |(cross d N).z| ≤ 2 := by
  have aux {a b c d : ℝ} (p : |a| ≤ 1) (q : |b| ≤ 1) (r : |c| ≤ 1) (t : |d| ≤ 1) :
      |a*b-c*d| ≤ 2 := by
    apply (abs_sub _ _).trans
    linarith only [abs_prod p q,abs_prod r t]
  exact ⟨aux h.y e.z h.z e.y,aux h.z e.x h.x e.z,aux h.x e.y h.y e.x⟩

theorem Site.boxes (C : Site r i A s) :
    UnitBox (leftD (r^10) A) ∧ UnitBox (rightD (r^10) A) ∧
    UnitBox (leftN (slope r i) (r^10) A) ∧ UnitBox (rightN (slope r i) (r^10) A) := by
  have av : |A| ≤ 1 := by linarith only [C.direction,C.drop 39 0,pow_pos C.pos 39]
  have cv : |r^10*(1-A)| ≤ 1 := by
    apply (abs_prod (abs_of_pos (pow_pos C.pos 10)).le
      (show |1-A| ≤ 2 by rw [abs_le]; constructor <;> linarith only [abs_le.mp av])).trans
    linarith only [C.drop 10 0,pow_pos C.pos 10]
  have d : |alpha (slope r i) (r^10) A| ≤ 1 := by
    linarith only [C.alpha_bound,C.drop 29 0,pow_pos C.pos 29]
  have e : |slope r i| ≤ 1 := by linarith only [C.tilt,C.drop 19 0,pow_pos C.pos 19]
  refine ⟨⟨?_,?_,cv⟩,⟨?_,av,cv⟩,⟨?_,?_,?_⟩,⟨?_,?_,e⟩⟩ <;>
    simp [leftD,rightD,leftN,rightN,av,d,e]

theorem Site.local_errors (C : Site r i A s) {a b w : ℝ}
    (ha : |a-r^24*s| ≤ 100*r^36) (hb : |b| ≤ 16*r^51) (hw : |w| ≤ 2) :
    |b*w| ≤ 32*r^51 ∧ |a*alpha (slope r i) (r^10) A| ≤ 15*r^53 ∧
      |(a-r^24*s)*slope r i| ≤ 200*r^55 := by
  have h : |a| ≤ 5*r^24 := by
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp ha,C.drop 36 24,pow_pos C.pos 36,
      abs_le.mp (abs_prod (abs_of_pos (pow_pos C.pos 24)).le C.signal)]
  exact ⟨(abs_prod hb hw).trans (by apply le_of_eq; ring),
    (abs_prod h C.alpha_bound).trans (by apply le_of_eq; ring),
    (abs_prod ha C.tilt).trans (by apply le_of_eq; ring)⟩

theorem Site.error_components (C : Site r i A s) {a b u v w : ℝ}
    (ha : |a-r^24*s| ≤ 100*r^36) (hb : |b| ≤ 16*r^51)
    (hu : |u| ≤ 2) (hv : |v| ≤ 2) (hw : |w| ≤ 2) :
    |a + b*u - r^24*s| ≤ r^28/1000 ∧
      |a * (-alpha (slope r i) (r^10) A) + b*v| ≤ r^28/1000 ∧
      |(a-r^24*s)*slope r i| + |b*w| ≤ 40*r^51 := by
  obtain ⟨p,c,d⟩ := C.local_errors ha hb hu
  have q := (C.local_errors ha hb hv).1
  have l := (C.local_errors ha hb hw).1
  refine ⟨?_,?_,?_⟩
  · apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp ha,abs_le.mp p,C.drop 36 28,C.drop 51 28,
      pow_pos C.pos 28]
  · apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp c,abs_le.mp q,C.drop 53 28,C.drop 51 28,
      pow_pos C.pos 28]
  · linarith only [d,l,C.drop 55 51,pow_pos C.pos 55]

theorem errors_z {a b z k x E : ℝ} (h : |(a-x)*k|+|b| ≤ E) :
    |z+(a*(-k)+b)-(z-k*x)| ≤ E ∧ |z+(a*k+b)-(z+k*x)| ≤ E := by
  rw [show z+(a*(-k)+b)-(z-k*x) = b - (a-x)*k by ring,
    show z+(a*k+b)-(z+k*x) = (a-x)*k+b by ring]
  exact ⟨(abs_sub _ _).trans (by rw [add_comm]; exact h),(abs_add_le _ _).trans h⟩

theorem Site.left_est (C : Site r i A s) (hy : |y| ≤ 1/(500*r)) (hz : |z| ≤ 10*r^18) :
    let P := leftLocal r i A s y z
    |P.x-(i+r^24*s)| ≤ r^28/100 ∧ |P.y-y| ≤ r^28/1000 ∧
      |P.z-(z-slope r i*(r^24*s))| ≤ 40*r^51 := by
  let p := leftRef r i A y z
  have h : D (slope r i) (r^10) ≠ 0 := by linarith only [C.den.1]
  have hp : leftPlane i (slope r i) (r^10) A p := rfl
  have dx : |p.x-i| ≤ r^28/125 := by
    rw [show p.x-i = alpha (slope r i) (r^10) A*y+slope r i*z by unfold p leftRef; simp; ring]
    exact (abs_add_le _ _).trans (C.offset hy hz)
  have q := C.q_error dx hy hz (v:=p.x-y) rfl
  obtain ⟨hd,_,hn,_⟩ := C.boxes
  obtain ⟨a,b⟩ := chart_error C.toSmall C.signal hd.length q
  obtain ⟨l,m,v⟩ := hd.product hn
  obtain ⟨X,Y,Z⟩ := C.error_components a b l m v
  unfold leftLocal
  rw [left_turn h hp]
  simp only [displaced,add,sm,Q,leftN,mul_one]
  refine ⟨?_,?_,?_⟩
  · simp only [p,leftRef,leftN] at dx X ⊢
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp X,abs_le.mp dx,pow_pos C.pos 28]
  · simp only [p,leftRef,add_sub_cancel_left]
    exact Y
  · exact (errors_z (z:=z) Z).1

theorem Site.right_est (C : Site r i A s) (hy : |y| ≤ 1/(500*r)) (hz : |z| ≤ 10*r^18) :
    let P := rightLocal r i A s y z
    |P.y-(i+r^24*s)| ≤ r^28/100 ∧ |P.x-y| ≤ r^28/1000 ∧
      |P.z-(z+slope r i*(r^24*s))| ≤ 40*r^51 := by
  let p := rightRef r i A y z
  have h : D (slope r i) (r^10) ≠ 0 := by linarith only [C.den.1]
  have hp : rightPlane i (slope r i) (r^10) A p := rfl
  have dx : |p.y-i| ≤ r^28/125 := by
    rw [show p.y-i = alpha (slope r i) (r^10) A*y-slope r i*z by unfold p rightRef; simp; ring]
    exact (abs_sub _ _).trans (C.offset hy hz)
  have q := C.q_error dx hy hz (abs_sub_comm y p.y)
  obtain ⟨_,hd,_,hn⟩ := C.boxes
  obtain ⟨a,b⟩ := chart_error C.toSmall C.signal hd.length q
  obtain ⟨l,m,v⟩ := hd.product hn
  obtain ⟨X,Y,Z⟩ := C.error_components a b m l v
  unfold rightLocal
  rw [right_turn h hp]
  simp only [displaced,add,sm,Q,rightN,mul_one]
  refine ⟨?_,?_,?_⟩
  · simp only [p,rightRef,rightN] at dx X ⊢
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp X,abs_le.mp dx,pow_pos C.pos 28]
  · simp only [p,rightRef,add_sub_cancel_left]
    exact Y
  · exact (errors_z (z:=z) Z).2

#print axioms Site.left_est
#print axioms Site.right_est

end SaddleMount.DividerPose
