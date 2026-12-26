import SolverFanBallLine
import SolverFanBallBlend

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

namespace Block
variable {n : ℕ} {μ z : ℝ} {ι : Type} (M : Profile n μ) (D : Fill.Mesh ι n)

def cap (z : ℝ) := {P ∈ cell M.K | P.2.2 = z}
def tile (z : ℝ) : ι → Face := D.face (fun i => mark M i 0 z)

theorem cap_convex (z : ℝ) : Convex ℝ (cap M z) := by
  intro P a Q b u v hu hv e
  refine ⟨cell_convex _ a.1 b.1 hu hv e,?_⟩
  change u*P.2.2+v*Q.2.2 = z
  rw [a.2,b.2,← add_mul,e,one_mul]

theorem cap_image (h : z ∈ UnitRange) :
    physical M '' cap M z = Fill.union (tile M D z) := by
  have p : cap M z = Fill.union (D.face (corner M z)) := by
    apply (sectionAt M h).triangles D (cap_convex M z)
    · intro i
      exact ⟨(corner_on M h i).1,rfl⟩
    · intro x hx i
      change 0 ≤ Fill.test (line M z i) x
      rw [test_line,← hx.2]
      exact hx.1.2 _
    intro x hx _
    exact hx.2.symm
  rw [p]
  exact (physical_blend M).tiles D (corner M z)

theorem cap_union :
    caps M = Fill.union (tile M D 0) ∪ Fill.union (tile M D 1) := by
  rw [← cap_image M D ⟨le_rfl,zero_le_one⟩,← cap_image M D ⟨zero_le_one,le_rfl⟩,
    ← image_union]
  unfold caps
  apply congrArg (Set.image (physical M))
  ext P
  exact and_or_left

#print axioms cap_union
end Block
end TriangleTree.Book.Jacket
