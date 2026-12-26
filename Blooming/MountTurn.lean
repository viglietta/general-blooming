import MountAxes
import Kinematics

noncomputable section
namespace SaddleMount

def Vector.spatial (p : Vector) : SaddleKin.V := ⟨p.x,p.y,p.z⟩

namespace Pair
open SaddleKin

def leftTurn (p : Pair) (r A s y z : ℝ) : SaddleKin.V :=
  turn (leftD (r^10) A)
    (leftH (1/r^3) (r^10) (intercept p.i p.k (1/r^3) (r^10)) A 0)
    (r^27*s/2) ⟨p.x y z,y,z⟩

def rightTurn (p : Pair) (r B t u w : ℝ) : SaddleKin.V :=
  turn (rightD (r^10) B)
    (rightH (1/r^3) (r^10) (intercept p.j p.l (-(1/r^3)) (r^10)) B 0)
    (r^27*t/2) ⟨u,p.v u w,w⟩

variable {r i j A B k m n : ℝ} {p : Pair}

theorem Small.den (S : Small r) (hk : |k| ≤ 2*r^19) : SaddleKin.D k (r^10) ≠ 0 := by
  have h := abs_prod hk (abs_of_pos (pow_pos S.pos 10)).le
  unfold SaddleKin.D
  linarith only [abs_le.mp h,S.drop 29 0]

theorem rates (d : SaddleKin.V) (he : sq d = m) (h : SaddleKin.D k (r^10) ≠ 0) (q s : ℝ) :
    q/SaddleKin.D k (r^10)*SaddleKin.U d (r^27*s/2) = q*speed r k m s ∧
    q/SaddleKin.D k (r^10)*SaddleKin.B d (r^27*s/2) = q*drift r k m s := by
  have h1 := (chart_pos d (r^27*s/2)).ne'
  unfold SaddleKin.U SaddleKin.B drift speed factor
  rw [← he]
  unfold SaddleKin.D at *
  constructor <;> field_simp

theorem leftTurn_eq (D0 : p.Design r) (ha : p.α = slope r p.k A)
    (hl : p.left = (axisL r A).cross (normalL r p.k A)) (n s t y z : ℝ) :
    p.leftTurn r A s y z = (p.Lft (p.chart r (axisL r A).sq n s t) y z).spatial := by
  let P : SaddleKin.V := ⟨p.x y z,y,z⟩
  have plane : leftPlane p.i p.k (r^10) A P := by
    simp only [P,leftPlane,x,ha]; rfl
  have he : sq (leftD (r^10) A) = (axisL r A).sq := by
    simp only [SaddleKin.sq,SaddleKin.dot,leftD,Vector.sq,axisL,pow_two]
  have den := D0.den D0.k
  unfold leftTurn
  rw [left_turn den plane]
  obtain ⟨a,b⟩ := rates _ he den (Q (1/r^3) (r^10) P) s
  rw [a,b]
  ext <;>
    simp only [displaced,SaddleKin.add,SaddleKin.sm,SaddleKin.cross,leftD,leftN,Q,P,Vector.spatial,Lft,chart,
      leftMove,ql,hl,ha,axisL,normalL,Vector.cross,slope,alpha,SaddleKin.D] <;> ring

theorem rightTurn_eq (D0 : p.Design r) (hb : p.β = slope r p.l B)
    (hr : p.right = (axisR r B).cross (normalR r p.l B)) (m s t u w : ℝ) :
    p.rightTurn r B t u w = (p.Rgt (p.chart r m (axisR r B).sq s t) u w).spatial := by
  let P : SaddleKin.V := ⟨u,p.v u w,w⟩
  have plane : rightPlane p.j p.l (r^10) B P := by
    simp only [P,rightPlane,v,hb]; rfl
  have he : sq (rightD (r^10) B) = (axisR r B).sq := by
    simp only [SaddleKin.sq,SaddleKin.dot,rightD,Vector.sq,axisR,pow_two]
  have den := D0.den D0.l
  unfold rightTurn
  rw [right_turn den plane]
  obtain ⟨a,b⟩ := rates _ he den (Q (1/r^3) (r^10) P) t
  rw [a,b]
  ext <;>
    simp only [displaced,SaddleKin.add,SaddleKin.sm,SaddleKin.cross,rightD,rightN,Q,P,Vector.spatial,Rgt,chart,
      rightMove,qr,hr,hb,axisR,normalR,Vector.cross,slope,alpha,SaddleKin.D] <;> ring

def row (r i j A : ℝ) (q : Pair) : Prop :=
  ∃ j' B' I' J' test', 1 ≤ |j-j'| ∧ |Band.lo J'| ≤ 4 ∧ q = mount r i j' A B' I' J' test'

def col (r i j B : ℝ) (q : Pair) : Prop :=
  ∃ i' A' I' J' test', 1 ≤ |i-i'| ∧ |Band.lo I'| ≤ 4 ∧ q = mount r i' j A' B I' J' test'

theorem mounted_crossing (S : Small r) {imax jmax s t : ℝ} {I J : Band}
    (i0 : 1 ≤ i) (i1 : i ≤ imax) (hi : imax ≤ 1/r)
    (j0 : 1 ≤ j) (j1 : j ≤ jmax) (hj : jmax ≤ 1/r)
    (ha : 0 ≤ A) (ha' : A ≤ 2*r^39) (hb : 0 ≤ B) (hb' : B ≤ 2*r^39)
    (hs : I.Contains s) (ht : J.Contains t) (h5 : |s| ≤ 5) (h5' : |t| ≤ 5) :
    let p := mount r i j A B I J true
    ∃ y z u w, p.InsideLeft r jmax y z (row r i j A) ∧ p.InsideRight r imax u w (col r i j B) ∧
      p.leftTurn r A s y z = p.rightTurn r B t u w ∧ (p.leftTurn r A s y z).z = p.goal s t := by
  intro p
  have ii : |i| ≤ 1/r := by rw [abs_of_pos (by linarith : 0 < i)]; exact i1.trans hi
  have jj : |j| ≤ 1/r := by rw [abs_of_pos (by linarith : 0 < j)]; exact j1.trans hj
  obtain ⟨D0,hm,hn⟩ := mounted S ii jj ha ha' hb hb' I J true
  have f : ∀ q, row r i j A q → p.OtherLeft q := by
    rintro q ⟨j',B',I',J',test',sep,band,rfl⟩
    exact ⟨rfl,rfl,by simp only [p,mount]; ring,sep,rfl,rfl,band⟩
  have g : ∀ q, col r i j B q → p.OtherRight q := by
    rintro q ⟨i',A',I',J',test',sep,band,rfl⟩
    exact ⟨rfl,rfl,by simp only [p,mount]; ring,sep,rfl,rfl,band⟩
  obtain ⟨y,z,u,w,l,r',eq,goal⟩ := D0.core_crossing hm hn rfl hs ht h5 h5' i0 i1 j0 j1 f g
  refine ⟨y,z,u,w,l,r',?_⟩
  rw [leftTurn_eq D0 (A := A) rfl rfl (axisR r B).sq s t,
    rightTurn_eq D0 (B := B) rfl rfl (axisL r A).sq s t]
  exact ⟨congrArg Vector.spatial eq,goal⟩

theorem mounted_clear (S : Small r) (hi : |i| ≤ 1/r) (hj : |j| ≤ 1/r)
    (ha : 0 ≤ A) (ha' : A ≤ 2*r^39) (hb : 0 ≤ B) (hb' : B ≤ 2*r^39)
    (I J : Band) (test : Bool) {s t : ℝ} (h5 : |s| ≤ 5) (h5' : |t| ≤ 5)
    (safe : test = true → 1/2 ≤ max (I.dist 1 s) (J.dist 1 t)) (y z u w : ℝ) :
    let p := mount r i j A B I J test
    p.Extents r y z u w → 0 ≤ p.depthL r y z → p.depthL r y z ≤ 2/r^3 →
    0 ≤ p.depthR r u w → p.depthR r u w ≤ 2/r^3 →
    let l := p.leftTurn r A s y z
    let h := p.rightTurn r B t u w
    ¬ (|l.x-h.x| ≤ r^47 ∧ |l.y-h.y| ≤ r^47 ∧ |l.z-h.z| ≤ r^47) := by
  intro p E h1 h2 h3 h4
  obtain ⟨D0,hm,hn⟩ := mounted S hi hj ha ha' hb hb' I J test
  have h := D0.chart_clear E h1 h2 h3 h4 hm hn h5 h5' safe
  dsimp only
  rw [leftTurn_eq D0 (A := A) rfl rfl (axisR r B).sq s t,
    rightTurn_eq D0 (B := B) rfl rfl (axisL r A).sq s t]
  exact fun bad => h ⟨bad.1,bad.2.1,bad.2.2⟩

#print axioms SaddleMount.Pair.mounted_crossing
#print axioms SaddleMount.Pair.mounted_clear

end Pair
end SaddleMount
