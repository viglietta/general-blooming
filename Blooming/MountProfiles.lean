import MountClear

noncomputable section
namespace SaddleMount.Pair

variable {p q : Pair} {r m n s t y z u w : ℝ}

structure OtherLeft (p q : Pair) : Prop where
  l : p.l = 2*p.L*p.j
  l' : q.l = 2*p.L*q.j
  rise : q.h = p.h + p.L*(q.j^2-p.j^2)
  sep : 1 ≤ |p.j-q.j|
  L : q.L = p.L
  D : q.D = p.D
  band : |q.B.lo| ≤ 4

structure OtherRight (p q : Pair) : Prop where
  k : p.k = 2*p.L*p.i
  k' : q.k = 2*p.L*q.i
  fall : q.h = p.h - p.L*(q.i^2-p.i^2)
  sep : 1 ≤ |p.i-q.i|
  L : q.L = p.L
  D : q.D = p.D
  band : |q.A.lo| ≤ 4

theorem Design.Dsmall (D : p.Design r) : p.D ≤ 1/10000 := by
  rw [D.D]
  linarith only [D.drop 24 0]

theorem Design.profile_gap (D : p.Design r) {I J : Band} {a b : ℝ}
    (sep : 1 ≤ |a-b|) (hL : q.L = p.L) (hD : q.D = p.D)
    (band : |J.lo| ≤ 4) (near : |y-a| ≤ 6*p.D) :
    p.L/2 < p.L*((a-b)^2 + 2*(a-b)*(y-a)) + p.penalty I (y-a) - q.penalty J (y-b) := by
  have hp := D.scales.Dpos
  have lp := D.scales.Lpos
  have dp := D.Dsmall
  have h : |a-b| ≤ (a-b)^2 := by
    rw [← sq_abs]
    nlinarith only [sep]
  have ad : |a-b| * p.D ≤ |a-b|/10000 := by
    linarith only [mul_le_mul_of_nonneg_left dp (abs_nonneg (a-b))]
  have residual := abs_prod (le_refl |a-b|) near
  have n : |y-b-p.D*J.lo| ≤ |a-b|+10*p.D := by
    have lo := abs_prod (abs_of_pos hp).le band
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp near,abs_le.mp lo,le_abs_self (a-b),neg_le_abs (a-b)]
  have d : J.dist q.D (y-b) ≤ |a-b|+10*p.D := by
    rw [hD]
    exact (Band.dist_le hp (I := J) ⟨le_rfl,J.ordered⟩).trans n
  have p1 : -(p.L*p.D/32) ≤ p.penalty I (y-a) := by
    rw [← Pair.g,D.g]
    exact D.penalty I _
  have p2 : q.penalty J (y-b) ≤ p.L*(|a-b|/4+3*p.D) := by
    rw [hD] at d
    unfold Pair.penalty Pair.g
    rw [hL,hD]
    split
    · linarith only [mul_le_mul_of_nonneg_left d lp.le,mul_pos lp hp]
    · linarith only [mul_nonneg lp.le (abs_nonneg (a-b)),mul_pos lp hp]
  have main : 1/2 < (a-b)^2 + 2*(a-b)*(y-a) - p.D/32 - (|a-b|/4+3*p.D) := by
    linarith only [h,sep,ad,dp,abs_le.mp residual]
  linarith only [p1,p2,mul_lt_mul_of_pos_left main lp]

theorem Design.left_gap (D : p.Design r) (B : p.OtherLeft q) (near : |y-p.j| ≤ 6*p.D) :
    q.lower y + p.L/2 < p.lower y := by
  have h := D.profile_gap (I := p.B) B.sep B.L B.D B.band near
  unfold lower
  rw [B.rise,B.l,B.l']
  linarith only [h]

theorem Design.right_gap (D : p.Design r) (B : p.OtherRight q) (near : |u-p.i| ≤ 6*p.D) :
    p.upper u + p.L/2 < q.upper u := by
  have h := D.profile_gap (I := p.A) B.sep B.L B.D B.band near
  unfold upper
  rw [B.fall,B.k,B.k']
  linarith only [h]

def InsideLeft (p : Pair) (r last y z : ℝ) (family : Pair → Prop) : Prop :=
  0 < y ∧ y < last + 1 ∧ z < r^6 ∧ p.lower y < z ∧
  ∀ q, family q → q.lower y < z

def InsideRight (p : Pair) (r last u w : ℝ) (family : Pair → Prop) : Prop :=
  0 < u ∧ u < last + 1 ∧ -(r^6) < w ∧ w < p.upper u ∧
  ∀ q, family q → w < q.upper u

theorem Design.core_crossing (D : p.Design r) (hm : |m| ≤ 3) (hn : |n| ≤ 3)
    (test : p.tested = true) (hs : p.A.Contains s) (ht : p.B.Contains t)
    (h5 : |s| ≤ 5) (h5' : |t| ≤ 5)
    {imax jmax : ℝ} (i0 : 1 ≤ p.i) (i1 : p.i ≤ imax)
    (j0 : 1 ≤ p.j) (j1 : p.j ≤ jmax)
    {f g : Pair → Prop} (left : ∀ q, f q → p.OtherLeft q)
    (right : ∀ q, g q → p.OtherRight q) :
    let R := p.chart r m n s t
    ∃ y z u w, p.InsideLeft r jmax y z f ∧ p.InsideRight r imax u w g ∧
      p.Lft R y z = p.Rgt R u w ∧ (p.Lft R y z).z = p.goal s t := by
  obtain ⟨d,hy,hu,hz,hw,l,r',eq,goal,_⟩ := D.crossing hm hn test hs ht h5 h5'
  refine ⟨p.Y t d,p.Z t d,p.U s d,p.V s d,?_,?_,eq,goal⟩
  · refine ⟨?_,?_,?_,l,?_⟩
    · linarith only [abs_le.mp hy,j0,D.Dsmall]
    · linarith only [abs_le.mp hy,j1,D.Dsmall]
    · linarith only [abs_le.mp hz,D.drop 18 6,pow_pos D.pos 6]
    · intro q hq
      linarith only [D.left_gap (left q hq) hy,l,D.scales.Lpos]
  · refine ⟨?_,?_,?_,r',?_⟩
    · linarith only [abs_le.mp hu,i0,D.Dsmall]
    · linarith only [abs_le.mp hu,i1,D.Dsmall]
    · linarith only [abs_le.mp hw,D.drop 18 6,pow_pos D.pos 6]
    · intro q hq
      linarith only [D.right_gap (right q hq) hu,r',D.scales.Lpos]

#print axioms SaddleMount.Pair.Design.core_crossing

end SaddleMount.Pair
