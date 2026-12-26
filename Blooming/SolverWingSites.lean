import SolverWingStation
import SolverWingWithin
import SolverBookBound

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open SaddleMount.DividerPose
open Book.Attach (small_rate sign)
open FanSample (center)

namespace Station
variable {E : Type} [Fintype E] {n : ℕ} (s : Station E n)
variable {t Z u B : ℝ}

theorem site (ht : s.p.Covers t) (p : 0 < Z) (a : |u| ≤ 4) :
    Site s.r (center s.i) (s.setup ht p).a u := by
  refine ⟨s.space.toSmall,?_,small_rate s.G s.space (sign s.d) s.blade,a⟩
  have d : (s.i:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast s.blade
  unfold center
  rw [abs_of_nonneg (by positivity)]
  exact d.trans s.space.room

theorem place (ht : s.p.Covers t) (p : 0 < Z) (a : |u| ≤ 4)
    (b : Site s.r (center s.j) B t) :
    (s.setup ht p).Place u B := ⟨s.site ht p a,b⟩

#print axioms place
end Station
end TriangleTree.Crossing
