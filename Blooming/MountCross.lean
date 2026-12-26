import Mount
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

noncomputable section
namespace SaddleMount.Pair

abbrev Errors := Fin 4 → ℝ

structure Pose where
  M : ℝ
  K : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  e : ℝ

variable (p : Pair) (R : Pose) (s t : ℝ)

def ql (y z : ℝ) := R.M + R.K * (p.x y z - y) - z
def qr (u w : ℝ) := R.M + R.K * (u - p.v u w) - w

def Lft (y z : ℝ) := p.leftMove y z (p.ql R y z * R.a) (p.ql R y z * R.b)
def Rgt (u w : ℝ) := p.rightMove u w (p.qr R u w * R.c) (p.qr R u w * R.e)

def Y (t : ℝ) (d : Errors) := p.j + p.D*t + d 0
def U (s : ℝ) (d : Errors) := p.i + p.D*s + d 1
def Z (t : ℝ) (d : Errors) := p.h + p.l*(p.D*t) + d 2
def V (s : ℝ) (d : Errors) := p.h - p.k*(p.D*s) + d 3

def goal := p.h + p.l*(p.D*t) - p.k*(p.D*s)

def correct (d : Errors) : Errors :=
  let a := p.Lft R (p.Y t d) (p.Z t d)
  let b := p.Rgt R (p.U s d) (p.V s d)
  ![d 0 + (b.y - a.y), d 1 + (a.x - b.x),
    d 2 + (p.goal s t - a.z), d 3 + (p.goal s t - b.z)]

set_option maxHeartbeats 1000000 in
theorem correct_affine (x y : Errors) (u : ℝ) (i : Fin 4) :
    p.correct R s t (x + u • y) i =
      p.correct R s t x i + u * (p.correct R s t y i - p.correct R s t 0 i) := by
  fin_cases i <;>
    simp [correct,Lft,Rgt,leftMove,rightMove,Y,Z,U,V,ql,qr,Pair.x,v] <;> ring

def rad (H : ℝ) : Errors := ![6*H,6*H,p.g/1000,p.g/1000]

structure ChartAt (H y z u w : ℝ) : Prop where
  loc : p.Local H y z u w (p.ql R y z * R.a) (p.qr R u w * R.c)
  ha : |p.ql R y z * R.a - p.D*s| ≤ H
  hc : |p.qr R u w * R.c - p.D*t| ≤ H
  hb : 0 ≤ p.ql R y z * R.b
  hbm : p.ql R y z * R.b ≤ p.g/10000
  he : 0 ≤ p.qr R u w * R.e
  hem : p.qr R u w * R.e ≤ p.g/10000

variable {p R s t} {H W : ℝ}

theorem inward (C : p.Scales H W) (d : Errors)
    (P : p.ChartAt R s t H (p.Y t d) (p.Z t d) (p.U s d) (p.V s d)) :
    ∀ i, |p.correct R s t d i| < p.rad H i := by
  let y := p.Y t d
  let z := p.Z t d
  let u := p.U s d
  let w := p.V s d
  let a := p.ql R y z * R.a
  let b := p.ql R y z * R.b
  let c := p.qr R u w * R.c
  let e := p.qr R u w * R.e
  have h0 : d 0 = y - p.j - p.D*t := by dsimp [y,Y]; ring
  have h1 : d 1 = u - p.i - p.D*s := by dsimp [u,U]; ring
  have h2 : d 2 = z - p.h - p.l*(p.D*t) := by dsimp [z,Z]; ring
  have h3 : d 3 = w - p.h + p.k*(p.D*s) := by dsimp [w,V]; ring
  have bh : |b| ≤ p.g/10000 := (abs_of_nonneg P.hb).le.trans P.hbm
  have eh : |e| ≤ p.g/10000 := (abs_of_nonneg P.he).le.trans P.hem
  have lx := abs_le.mp (abs_prod (C.lx.trans C.Wsmall) bh)
  have ly := abs_le.mp (abs_prod (C.ly.trans C.Wsmall) bh)
  have rx := abs_le.mp (abs_prod (C.rx.trans C.Wsmall) eh)
  have ry := abs_le.mp (abs_prod (C.ry.trans C.Wsmall) eh)
  have lz := abs_le.mp (abs_prod (abs_le.mpr ⟨by linarith [C.lz],C.lz'⟩) bh)
  have rz := abs_le.mp (abs_prod C.rz eh)
  have ka := abs_le.mp ((abs_prod (le_refl |p.k|) P.ha).trans C.kH)
  have lc := abs_le.mp ((abs_prod (le_refl |p.l|) P.hc).trans C.lH)
  intro i
  fin_cases i
  · change |d 0 + ((p.rightMove u w c e).y - (p.leftMove y z a b).y)| < 6*H
    simp only [rightMove,leftMove]
    apply abs_lt.mpr
    constructor <;> linarith only [h0, abs_le.mp P.loc.v0, abs_le.mp P.loc.aa, ly, ry,
      abs_le.mp P.hc, C.gH, C.Hpos]
  · change |d 1 + ((p.leftMove y z a b).x - (p.rightMove u w c e).x)| < 6*H
    simp only [rightMove,leftMove]
    apply abs_lt.mpr
    constructor <;> linarith only [h1, abs_le.mp P.loc.x0, abs_le.mp P.loc.bc, lx, rx,
      abs_le.mp P.ha, C.gH, C.Hpos]
  · change |d 2 + (p.goal s t - (p.leftMove y z a b).z)| < p.g/1000
    simp only [leftMove,goal]
    apply abs_lt.mpr
    constructor <;> linarith only [h2,lz,ka,C.gpos]
  · change |d 3 + (p.goal s t - (p.rightMove u w c e).z)| < p.g/1000
    simp only [rightMove,goal]
    apply abs_lt.mpr
    constructor <;> linarith only [h3,rz,lc,C.gpos]

theorem allowance (C : p.Scales H W) (test : p.tested = true)
    {I : Band} {x m : ℝ} (hk : |m| * H ≤ p.g/10000) (ht : I.Contains t)
    (dx : |x - p.D*t| ≤ 6*H) :
    |m * (x - p.D*t)| + p.penalty I x < -(p.g/1000) := by
  have h1 := abs_prod (le_refl |m|) dx
  have h2 := mul_le_mul_of_nonneg_left ((Band.dist_le C.Dpos ht).trans dx) C.Lpos.le
  have h3 : p.L * H ≤ p.g / 1000 := by
    unfold g
    linarith only [mul_le_mul_of_nonneg_left C.Hsmall C.Lpos.le]
  simp only [penalty,test,ite_true]
  linarith only [C.gpos,hk,h1,h2,h3]

theorem interior (C : p.Scales H W) (test : p.tested = true)
    (hs : p.A.Contains s) (ht : p.B.Contains t)
    (d : Errors) (hd : ∀ i, |d i| ≤ p.rad H i) :
    p.lower (p.Y t d) < p.Z t d ∧ p.V s d < p.upper (p.U s d) := by
  have h0 : |p.Y t d - p.j - p.D*t| ≤ 6*H := by
    rw [show p.Y t d - p.j - p.D*t = d 0 by unfold Y; ring]
    exact hd 0
  have h1 : |p.U s d - p.i - p.D*s| ≤ 6*H := by
    rw [show p.U s d - p.i - p.D*s = d 1 by unfold U; ring]
    exact hd 1
  have h2 : |d 2| ≤ p.g/1000 := hd 2
  have h3 : |d 3| ≤ p.g/1000 := hd 3
  constructor
  · unfold lower Z
    linarith only [allowance C test C.lH ht h0,
      le_abs_self (p.l * (p.Y t d - p.j - p.D*t)),abs_le.mp h2]
  · unfold upper V
    linarith only [allowance C test C.kH hs h1,
      le_abs_self (p.k * (p.U s d - p.i - p.D*s)),abs_le.mp h3]

theorem crossing (C : p.Scales H W) (test : p.tested = true)
    (hs : p.A.Contains s) (ht : p.B.Contains t)
    (locality : ∀ d : Errors, (∀ i, |d i| ≤ p.rad H i) →
      p.ChartAt R s t H (p.Y t d) (p.Z t d) (p.U s d) (p.V s d)) :
    ∃ d : Errors, (∀ i, |d i| < p.rad H i) ∧
      p.lower (p.Y t d) < p.Z t d ∧ p.V s d < p.upper (p.U s d) ∧
      p.Lft R (p.Y t d) (p.Z t d) = p.Rgt R (p.U s d) (p.V s d) ∧
      (p.Lft R (p.Y t d) (p.Z t d)).z = p.goal s t ∧
      ∀ d', p.correct R s t d' = d' → d' = d := by
  have pos : ∀ i, 0 < p.rad H i := by
    intro i
    have h := C.Hpos
    have g := C.gpos
    fin_cases i <;> simp [rad] <;> positivity
  obtain ⟨d,hd,fix,uniq⟩ := affine_box (p.correct R s t) (p.rad H) pos
    (p.correct_affine R s t) (fun x h => inward C x (locality x h))
  obtain ⟨l,r⟩ := interior C test hs ht d (fun i => (hd i).le)
  let a := p.Lft R (p.Y t d) (p.Z t d)
  let b := p.Rgt R (p.U s d) (p.V s d)
  have h0 : d 0 + (b.y - a.y) = d 0 := congrFun fix 0
  have h1 : d 1 + (a.x - b.x) = d 1 := congrFun fix 1
  have h2 : d 2 + (p.goal s t - a.z) = d 2 := congrFun fix 2
  have h3 : d 3 + (p.goal s t - b.z) = d 3 := congrFun fix 3
  have eq : a = b := by
    have hx : a.x = b.x := by linarith
    have hy : a.y = b.y := by linarith
    have hz : a.z = b.z := by linarith
    change Vector.mk a.x a.y a.z = Vector.mk b.x b.y b.z
    rw [hx,hy,hz]
  exact ⟨d,hd,l,r,eq,show a.z = p.goal s t by linarith,uniq⟩

#print axioms SaddleMount.Pair.crossing

end SaddleMount.Pair
