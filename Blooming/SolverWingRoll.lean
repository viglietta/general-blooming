import SolverWingEffects
import SolverWingIdeal

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open Scale SaddleKin SaddleMount.DividerPose
namespace Chart
variable (c : Chart)

def axisL := leftD (c.r^10) c.a
def axisR := rightD (c.r^10) c.a
def fulcrumL :=
  leftH (1/c.r^3) (c.r^10)
    (intercept (FanSample.center c.i) (slope c.r (FanSample.center c.i)) (1/c.r^3) (c.r^10)) c.a 0
def fulcrumR :=
  rightH (1/c.r^3) (c.r^10)
    (intercept (FanSample.center c.i) (slope c.r (FanSample.center c.i)) (-(1/c.r^3)) (c.r^10)) c.a 0
def roll (s : ℝ) (b : Bool) :=
  turn (if b then c.axisR else c.axisL) (if b then c.fulcrumR else c.fulcrumL) (c.r^27*s/2)

def swap (v : V) : V := ⟨v.y,v.x,-v.z⟩

theorem left0 (s x z : ℝ) :
    c.roll s false (c.material (c.r^26*x) z) = c.localAt s x z false := rfl

theorem right0 (s x z : ℝ) :
    c.roll s true (swap (c.material (c.r^26*x) z)) = c.localAt s x z true := by
  unfold localAt roll
  simp only [↓reduceIte]
  congr 1
  simp only [swap,material,rightRef,SaddleMount.DividerPose.slope,Book.Attach.tangent,FanSample.center,mul_neg,sub_neg_eq_add]

variable {s B H x F z : ℝ} {v : V}

def turned (s x z : ℝ) (v : V) (b : Bool) :=
  let t := SaddleKin.add (c.material (c.r^26*x) z) v
  c.roll s b (if b then swap t else t)

theorem errorL (m : c.Place s B)
    (a : Ribbon c.r H F v) (p : 0 ≤ F) (q : F ≤ 20000*c.r^44) :
    Capped ((24*maxMove H)*c.r^54)
      (SaddleKin.sub (c.turned s x z v false) (SaddleKin.add (c.localAt s x z false) v)) := by
  rw [← c.left0]
  exact correction m.1.toSmall m.1.signal (a.max m.1.toSmall p q) m.1.boxes.1 c.fulcrumL _

theorem errorR (m : c.Place s B)
    (a : Ribbon c.r H F v) (p : 0 ≤ F) (q : F ≤ 20000*c.r^44) :
    Capped ((24*maxMove H)*c.r^54)
      (SaddleKin.sub (c.turned s x z v true) (SaddleKin.add (c.localAt s x z true) (swap v))) := by
  have e (x y : V) : swap (SaddleKin.add x y) = SaddleKin.add (swap x) (swap y) := by
    ext <;> simp [swap,SaddleKin.add]
    ring
  simp only [turned,↓reduceIte,e]
  rw [← c.right0]
  exact correction m.1.toSmall m.1.signal (a.max m.1.toSmall p q).flip m.1.boxes.2.1 c.fulcrumR _

#print axioms errorR
end Chart
end TriangleTree.Crossing
