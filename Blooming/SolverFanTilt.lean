import SolverFanUnits

noncomputable section
namespace TriangleTree.Blade
open SaddleKin (V)
open Scale

variable {r D H : ℝ} {e n b : V}

private theorem total (l : 32 ≤ H) (m : D + (D*D + D*D) ≤ H) :
    7*D ≤ H := by
  rcases le_total D 3 with a|a
  · linarith
  nlinarith only [a,m,sq_nonneg (D-3)]

private theorem small_mul {x y : ℝ} (p : |x| ≤ 1) (q : |y| ≤ D) :
    |x*y| ≤ D := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) p).trans q

theorem normal_y (nx : |b.x| ≤ 1) (ex : |e.x| ≤ 1)
    (a : Bound r 10 (2*D) e.z) (c : Bound r 10 D b.z)
    (l : 32 ≤ H) (m : D + (D*D+D*D) ≤ H) (p : 0 ≤ r) :
    Bound r 10 H (SaddleKin.cross b e).y := by
  refine ⟨by linarith only [l],?_⟩
  change |b.z*e.x-b.x*e.z| ≤ H*r^10
  rw [mul_comm b.z]
  refine (abs_sub _ _).trans ((add_le_add (small_mul ex c.size) (small_mul nx a.size)).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [total l m,c.pos]) (pow_nonneg p 10)

theorem normal_z (ub : SaddleKin.sq b = 1) (ue : SaddleKin.sq e = 1)
    (pb : 0 ≤ b.x) (pe : 0 ≤ e.y)
    (a : Bound r 3 (2*D) e.x) (c : Bound r 3 (2*D) e.z)
    (d : Bound r 3 D b.y) (f : Bound r 3 D b.z)
    (l : 32 ≤ H) (m : D + (D*D+D*D) ≤ H) (p : 0 ≤ r) :
    Bound r 3 H ((SaddleKin.cross b e).z-1) := by
  have u := unit_bound ue
  have bx : |b.x-1| ≤ D*r^3 + D*r^3 :=
    (unit_near pb (y:=b.y) (z:=b.z)
      (by simpa only [pow_two,SaddleKin.sq,SaddleKin.dot] using ub)).trans
      (add_le_add d.size f.size)
  have ey : |e.y-1| ≤ 2*D*r^3 + 2*D*r^3 := by
    apply (unit_near pe (y:=e.x) (z:=e.z) _).trans (add_le_add a.size c.size)
    simp only [SaddleKin.sq,SaddleKin.dot] at ue
    linarith only [ue]
  refine ⟨by linarith only [l],?_⟩
  rw [show (SaddleKin.cross b e).z-1 = e.y*(b.x-1)+(e.y-1)-e.x*b.y by
    simp only [SaddleKin.cross]; ring]
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add (small_mul u.2.1 bx) ey)) (small_mul u.1 d.size)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right (total l m) (pow_nonneg p 3)]

end TriangleTree.Blade
