import AxisHub
import SolverSampleShellWorld

noncomputable section
namespace TriangleTree.Book.Attach.AxisChart
open SaddleKin FreeNet Backbone
open SaddleShell (Point sqDist volume)
open TriangleTree.Deform
open TriangleTree.Book.Jacket (sq_lower sq_upper)
set_option maxHeartbeats 520000
variable {r : ℝ} {a b : V} (h : Data r a b)

def coeff (h : Data r a b) (f : V → ℝ) : Point :=
  (f (frame h).z, f (frame h).x, f (frame h).y)

theorem difference (p q : Point) :
    forward h p - forward h q =
      columns (coeff h V.x) (coeff h V.y) (coeff h V.z) (p-q) := by
  change (dot (frame h).z (sub (point p) a),dot (frame h).x (sub (point p) a),
    dot (frame h).y (sub (point p) a)) -
    (dot (frame h).z (sub (point q) a),dot (frame h).x (sub (point q) a),
    dot (frame h).y (sub (point q) a)) = _
  ext <;> simp [columns,coeff,dot,sub,point] <;> ring

theorem orient_back {p q u v : Point}
    (e : orient p q u v ≠ 0) :
    orient (backward h p) (backward h q) (backward h u) (backward h v) ≠ 0 := by
  intro bad
  have f (x y z w : Point) : orient (forward h x) (forward h y) (forward h z) (forward h w) =
      volume (coeff h V.x) (coeff h V.y) (coeff h V.z) * orient x y z w := by
    rw [orient,difference,difference,difference,volume_columns]
    rfl
  have g := f (backward h p) (backward h q) (backward h u) (backward h v)
  rw [read_back,read_back,read_back,read_back,bad,mul_zero] at g
  exact e g

theorem general_back {ι : Type} {p : ι → Point} (g : General p) :
    General (backward h ∘ p) := fun i hi => orient_back h (g i hi)

theorem control (p q : Point) :
    dist (backward h p) q ≤ 2 * dist p (forward h q) := by
  have a := sq_lower (backward h p) q
  have b := square h (backward h p) q
  rw [read_back] at b
  rw [← b] at a
  exact le_of_sq_le_sq (a.trans (sq_upper _ _)) (by positivity)

#print axioms general_back
#print axioms control
end TriangleTree.Book.Attach.AxisChart
end
