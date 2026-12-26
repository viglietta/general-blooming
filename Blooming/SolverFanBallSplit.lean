import SolverFanBallInside

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

namespace Fill
open FanSample.Deck (vertices)
variable {a b x z : ℝ}

theorem halves (p : 0 < a) (q : 0 < b) (h : z ∈ UnitRange) (lo : 0 ≤ x)
    (hi : x ≤ (1-z)*a+z*b) :
    (x,z,(0:ℝ)) ∈ convexHull ℝ (vertices ⟨(0,0,0),(a,0,0),(b,1,0)⟩) ∪
      convexHull ℝ (vertices ⟨(0,0,0),(b,1,0),(0,1,0)⟩) := by
  rcases le_total (b*z) x with t|t
  · refine Or.inl (inside (s:=1) (P:=(x,z,0)) (U:=(0,0,0)) (V:=(a,0,0)) (W:=(b,1,0))
      rfl rfl rfl one_ne_zero ?_ ?_ ?_ ?_)
    · simpa [det] using p.ne'
    · simpa [det] using mul_nonneg p.le h.1
    · simp only [det,one_mul]
      linarith only [hi]
    simp only [det,one_mul]
    linarith only [t]
  refine Or.inr (inside (s:=1) (P:=(x,z,0)) (U:=(0,0,0)) (V:=(b,1,0)) (W:=(0,1,0))
    rfl rfl rfl one_ne_zero ?_ ?_ ?_ ?_)
  · simpa [det] using q.ne'
  · simp only [det,one_mul]
    linarith only [t]
  · simp only [det,one_mul]
    linarith only [mul_le_of_le_one_right q.le h.2]
  simp only [det,one_mul]
  linarith only [lo]

#print axioms halves
end Fill
end TriangleTree.Book.Jacket
