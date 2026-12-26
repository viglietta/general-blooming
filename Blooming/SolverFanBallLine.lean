import SolverFanBallCycle

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

namespace Block
variable {n : ℕ} {μ z : ℝ} (M : Profile n μ)

def corner (z : ℝ) (i : Fin (n+1)) := M.A.edge i 0 z

def line (z : ℝ) (i : Fin (n+1)) : Point :=
  (-(M.K i).a,-(M.K i).b,(M.K i).h+z*(M.K i).shift)

theorem test_line (z : ℝ) (i : Fin (n+1)) (P : Point) :
    Fill.test (line M z i) P = (M.K i).slack P.1 P.2.1 z := by
  simp only [Fill.test,line,Side.slack]
  ring

theorem at_end (h : z ∈ UnitRange) (i : Fin (n+1)) :
    corner M z (i+1) = M.A.edge i 1 z := by
  apply (M.A.edge_contacts M.F (show (0:ℝ) ∈ UnitRange from ⟨le_rfl,zero_le_one⟩)
    (show (1:ℝ) ∈ UnitRange from ⟨zero_le_one,le_rfl⟩) h).mpr
  exact .inr ⟨.inl ⟨by rw [M.left,add_sub_cancel_right],rfl⟩,
    .inr ⟨(M.right i).symm,rfl⟩⟩

theorem corner_on (h : z ∈ UnitRange) (i : Fin (n+1)) :
    OnSide M.K i (corner M z i).1 (corner M z i).2.1 z :=
  M.A.edge_on M.F i (show (0:ℝ) ∈ UnitRange from ⟨le_rfl,zero_le_one⟩) h

theorem off_edge (h : z ∈ UnitRange) (i j : Fin (n+1))
    (a : j ≠ i) (b : j ≠ i+1) :
    0 < (M.K i).slack (corner M z j).1 (corner M z j).2.1 z := by
  refine lt_of_le_of_ne ((corner_on M h j).1.2 i) ?_
  intro e
  rcases M.A.edge_meets M.F a
    (show (0:ℝ) ∈ UnitRange from ⟨le_rfl,zero_le_one⟩) h e.symm with ⟨u,_⟩|⟨_,u⟩
  · rw [M.left] at u
    exact b (by rw [u,sub_add_cancel])
  exact zero_ne_one u

def sectionAt (h : z ∈ UnitRange) : Fill.Polygon n where
  X := corner M z
  L := line M z
  next i := by simpa only [M.right] using (M.A.r i).different
  skip i := by simpa only [M.left,M.right] using M.A.distinct i
  atLeft i := by rw [test_line]; exact (corner_on M h i).2
  atRight i := by
    rw [test_line,at_end M h]
    exact (M.A.edge_on M.F i (show (1:ℝ) ∈ UnitRange from ⟨zero_le_one,le_rfl⟩) h).2
  strict i j a b := by rw [test_line]; exact off_edge M h i j a b

#print axioms sectionAt
end Block
end TriangleTree.Book.Jacket
