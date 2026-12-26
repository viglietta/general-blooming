import SolverWingReach
import SolverWingRoom
import SolverWingTilt

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

namespace Station
variable {E : Type} [Fintype E] {n : ℕ} (s : Station E n)
variable {t Z level : ℝ} (ht : s.p.Covers t) (p : 0 < Z)
  (lower : 3*s.r^45 ≤ Z) (upper : Z ≤ s.r^44)
  (budget : |Z*level| ≤ 30000*s.r^44)
include lower upper budget

theorem aperture :
    Aperture ((s.setup ht p).window (s.positive ht p)) s.r Z level := by
  let a := s.setup ht p
  have h : 0 < a.headroom := s.positive ht p
  refine ⟨s.space.toSmall,upper,p,a.tilt h s.fit s.space.toSmall s.index lower,
    a.budget h s.fit budget,?_,?_,?_,a.distances.1,a.distances.2⟩
  · change 1/2 ≤ s.r^30*(Z*(a.headroom/Z))
    rw [mul_div_cancel₀ _ p.ne']
    exact s.deep ht p
  · exact s.sight (u:=s.p.low) (s.fit.endpoint false)
  · exact s.sight (u:=s.p.high) (s.fit.endpoint true)

theorem closed_test (i j : Fin 4) :
    Sample.Clear ⟨(s.setup ht p).window (s.positive ht p),i,j,s.r^26,level⟩ :=
  (s.aperture ht p lower upper budget).fit i j

#print axioms closed_test
end Station
end TriangleTree.Crossing
