import SolverWingRoll
import SolverWingProbeReal
import SolverBookRodrigues

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open SaddleKin (V coords)
open SaddleShell (Placement)
open Scale

structure MotionData (r H : ℝ) where
  lo : V
  hi : V
  f : ℝ
  g : ℝ
  first : Deflection r H f lo
  last : Deflection r H g hi
  low : 0 ≤ f
  high : 0 ≤ g
  start : f ≤ 20000*r^44
  finish : g ≤ 20000*r^44

def MotionData.amount {r H : ℝ} (m : MotionData r H) (w : Window) := mean w.fraction m.f m.g

namespace Chart
variable (c : Chart) {H : ℝ} (m : MotionData c.r H) (s : ℝ) (b : Bool)

def pivot : Placement := Book.Attach.rollPlace (if b then c.axisR else c.axisL)
  (if b then c.fulcrumR else c.fulcrumL) (c.r^27*s/2)

def moving (P : Placement) :=
  transport P (transport (c.pivot s b) (moved (c.triangle b) b m.lo m.hi))

theorem turn_point (x z : ℝ) (v : V) :
    (c.pivot s b).f (orient b (c.material (c.r^26*x) z) + orient b v) =
      coords (c.turned s x z v b) := by
  have eq (q : V) : orient b q + orient b v =
      coords (if b then swap (SaddleKin.add q v) else SaddleKin.add q v) := by
    cases b <;> simp [orient,coords,swap,SaddleKin.add]
    ring
  rw [eq]
  rfl

variable (h : 0 < c.headroom)

theorem amounts :
    0 ≤ m.amount (c.window h) ∧ m.amount (c.window h) ≤ 20000*c.r^44 := by
  have d := c.distances
  have p := pow_pos c.pos 24
  have u : c.lower.y ≤ c.v := by linarith only [d.1,p]
  have v : c.v ≤ c.upper.y := by linarith only [d.2,p]
  obtain ⟨l,r⟩ := (c.window h).range u v
  exact mean_bounds l r m.low m.high m.start m.finish

theorem track (i j : Fin 4) {level : ℝ}
    (a : Aperture (c.window h) c.r c.Z level)
    (x : Vec) (d : ∀ k, |x k| ≤ 1) (t : 32 ≤ H) (P : Placement) :
    ∃ D, Ribbon c.r H (m.amount (c.window h)) D ∧
      (c.probe h i j level).point x (c.moving m s b P) =
        P.f (coords (c.turned s (x i) (level+x j) D b)) := by
  have f : Bound c.r 44 (2*10000) m.f :=
    ⟨by norm_num,by rw [abs_of_nonneg m.low]; norm_num; exact m.start⟩
  have g : Bound c.r 44 (2*10000) m.g :=
    ⟨by norm_num,by rw [abs_of_nonneg m.high]; norm_num; exact m.finish⟩
  obtain ⟨D,r,k⟩ := c.displaced h i j level a x d t (c.pivot s b) b m.first m.last f g
  refine ⟨D,r,?_⟩
  rw [moving,evaluate,k,c.turn_point]

#print axioms track
end Chart
end TriangleTree.Crossing
