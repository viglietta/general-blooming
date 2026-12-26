import SolverWingChord
import KinematicPanel

noncomputable section
namespace TriangleTree.Book.Attach
open SaddleKin
set_option maxHeartbeats 350000

variable {r : ℝ} {n : ℕ}

def reach (r : ℝ) := 1/r^40
def travel (r t : ℝ) := -reach r * t

def lift (d : Side) (r x y : ℝ) : V := match d with
  | .left => ⟨x,y,1/r^3 + r^10*(x-y)⟩
  | .right => ⟨y,x,1/r^3 + r^10*(y-x)⟩

theorem point_on (d : Side) (r x y : ℝ) : Q (1/r^3) (r^10) (lift d r x y) = 0 := by
  cases d <;> exact sub_self _

theorem transverse (d : Side) (r x y : ℝ) : d.Y (lift d r x y) = y := by cases d <;> rfl

theorem lifted_line (d : Side) (p : 0 < r) {t x A B : ℝ} (e : A-B*t = x) :
    lift d r x (travel r t) =
      d.hinge (1/r^3) (r^10) A (B/reach r) (travel r t) := by
  have u : reach r ≠ 0 := by unfold reach; positivity
  have a : x = line A (B/reach r) (travel r t) := by
    rw [← e,line,travel]
    field_simp
    ring
  rw [a]
  cases d <;> rfl

def vertex (C : Balance.Chain n) (d : Side) (r : ℝ) (i : ℕ) :=
  lift d r (C.place i) (travel r (C.time i))

variable (C : Balance.Chain n) (d : Side) {i j : ℕ}

theorem vertex_on (r : ℝ) (i : ℕ) : Q (1/r^3) (r^10) (vertex C d r i) = 0 :=
  point_on _ _ _ _

theorem edge_start (p : 0 < r) (u : i < n) :
    vertex C d r i = d.hinge (1/r^3) (r^10) (C.line i) (C.slope i/reach r)
      (travel r (C.time i)) := lifted_line d p (C.touches u.le)

theorem edge_stop (p : 0 < r) (u : i < n) :
    vertex C d r (i+1) = d.hinge (1/r^3) (r^10) (C.line i) (C.slope i/reach r)
      (travel r (C.time (i+1))) := lifted_line d p (C.meets u)

theorem diagonal (p : 0 < r) (a : i < j) (b : j ≤ n) :
    let f := d.hinge (1/r^3) (r^10) (C.intercept i j) (C.chordSlope i j/reach r)
    vertex C d r i = f (travel r (C.time i)) ∧
    vertex C d r j = f (travel r (C.time j)) :=
  ⟨lifted_line d p (C.chord a b).1,lifted_line d p (C.chord a b).2⟩

theorem strict (p : 0 < r) (a : i < j) (b : j ≤ n) :
    d.Y (vertex C d r j) < d.Y (vertex C d r i) := by
  simp only [vertex,transverse,travel]
  exact mul_lt_mul_of_neg_left (C.increasing a b) (neg_neg_of_pos (by unfold reach; positivity))

#print axioms edge_start
#print axioms edge_stop
#print axioms diagonal
#print axioms strict
end TriangleTree.Book.Attach
