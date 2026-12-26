import SolverWingNeighborhood
import SolverBookResidual

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open Scale SaddleMount.DividerPose
open Book.Attach (Initial Shift)
open SaddleKin (V point coords)
open SaddleShell (Point Placement)

structure Located (r Z ε i j h : ℝ) (p : Point) : Prop where
  x : |p.1-i| ≤ r^26*ε/2
  y : |p.2.1-j| ≤ r^26*ε/2
  z : |p.2.2-h| ≤ Z*ε

def Support (r σ i j u Z ε : ℝ) (P : Placement) :=
  ∃ f : ℝ, |σ*f-σ*u| ≤ Z*ε/2 ∧
    ∀ p : V, Initial r i j p → Shift r σ p (point (P.f (coords p))) f

variable {r H Z ε i j A B s t u v w h σ f : ℝ} {p : V} {P : Placement}

theorem translate (a : Site r i A s) (b : Site r j B t) (e : Tolerance r H Z ε)
    (c : Readout r H u v w p)
    (l : |u-(i+r^24*s)| ≤ r^26) (d : |v-(j+r^24*t)| ≤ r^26)
    (z : |w-goal r i j s t| ≤ 60000*r^44)
    (m : Support r σ i j f Z ε P) (k : 2*σ ≤ r^44) (y : w+σ*f = h) :
    Located r Z ε u v h (P.f (coords p)) := by
  obtain ⟨g,o,a₀⟩ := m
  have q := a₀ p (prepared a b e c l d z)
  refine ⟨(abs_sub_le _ p.x _).trans ((add_le_add q.x c.x).trans (by rw [add_comm]; exact e.plane)),
    (abs_sub_le _ p.y _).trans ((add_le_add q.y c.y).trans (by rw [add_comm]; exact e.plane)),?_⟩
  let v := point (P.f (coords p))
  change |v.z-h| ≤ _
  rw [← y,show v.z-(w+σ*f) = ((p.z-w)+(v.z-p.z-σ*g))+(σ*g-σ*f) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [← add_halves (Z*ε)]
  refine add_le_add ?_ o
  exact (abs_add_le _ _).trans ((add_le_add c.z q.linear).trans (e.height k))

theorem test_depth (e : Tolerance r H Z ε) {level x : ℝ}
    (h : |Z*level| ≤ 30000*r^44) (k : |x| ≤ 1) :
    |Z*(level+x)| ≤ 40000*r^44 := by
  rw [mul_add]
  have a : |Z*x| ≤ r^44 := by
    rw [abs_mul,abs_of_pos e.zoom]
    exact (mul_le_of_le_one_right e.zoom.le k).trans e.upper
  exact (abs_add_le _ _).trans (by linarith only [h,a,pow_pos e.pos 44])

#print axioms translate
end TriangleTree.Crossing
