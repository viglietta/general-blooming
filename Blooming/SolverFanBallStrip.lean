import SolverFanBallProjection
import SolverFanBallSplit

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

namespace Block
open Fill (rays)
open FanSample.Deck (vertices)
variable {n : ℕ} {μ : ℝ} (M : Profile n μ) (i : Fin (n+1))

def corners4 : Fin 4 → Point :=
  ![M.A.edge i 0 0,M.A.edge i 1 0,M.A.edge i 1 1,M.A.edge i 0 1]

def strip : Fin 2 → Face :=
  (rays (n:=3) (by decide)).face (physical M ∘ corners4 M i)

theorem strip_front :
    strip M i 0 = ⟨mark M i 0 0,mark M i 1 0,mark M i 1 1⟩ := rfl

theorem strip_back :
    strip M i 1 = ⟨mark M i 0 0,mark M i 1 1,mark M i 0 1⟩ := rfl

private theorem four (k : Fin 4) : corners4 M i k ∈ side M i := by
  have a : (0:ℝ) ∈ UnitRange := ⟨le_rfl,zero_le_one⟩
  have b : (1:ℝ) ∈ UnitRange := ⟨zero_le_one,le_rfl⟩
  fin_cases k
  · exact along M i a a
  · exact along M i b a
  · exact along M i b b
  exact along M i a b

private theorem projected_cover :
    project M i '' side M i ⊆ Fill.union
      ((rays (n:=3) (by decide)).face (project M i ∘ corners4 M i)) := by
  let f : Fin 2 → Face :=
    (rays (n:=3) (by decide)).face (project M i ∘ corners4 M i)
  have a : (0:ℝ) ∈ UnitRange := ⟨le_rfl,zero_le_one⟩
  have b : (1:ℝ) ∈ UnitRange := ⟨zero_le_one,le_rfl⟩
  have l : f 0 = ⟨(0,0,0),(span M i 0,0,0),(span M i 1,1,0)⟩ := by
    change Face.mk (project M i (M.A.edge i 0 0)) (project M i (M.A.edge i 1 0))
      (project M i (M.A.edge i 1 1)) = _
    rw [projected M i 0 a,projected M i 1 a,projected M i 1 b,zero_mul,one_mul,one_mul]
  have r : f 1 = ⟨(0,0,0),(span M i 1,1,0),(0,1,0)⟩ := by
    change Face.mk (project M i (M.A.edge i 0 0)) (project M i (M.A.edge i 1 1))
      (project M i (M.A.edge i 0 1)) = _
    rw [projected M i 0 a,projected M i 1 b,projected M i 0 b,zero_mul,one_mul,zero_mul]
  rintro _ ⟨x,p,rfl⟩
  obtain ⟨u,h,z,k,rfl⟩ := parameter M i p
  rw [projected M i u k]
  have d := (span_pos M i k).le
  have y := Fill.halves (span_pos M i a) (span_pos M i b) k (mul_nonneg h.1 d)
    ((mul_le_of_le_one_left d h.2).trans_eq (span_formula M i z))
  rw [← l,← r] at y
  rcases y with m|m
  · exact mem_iUnion.mpr ⟨0,m⟩
  exact mem_iUnion.mpr ⟨1,m⟩

theorem strip_image : wall M i = Fill.union (strip M i) := by
  have h := (project_blend M i).reflect (rays (n:=3) (by decide)) (corners4 M i)
    (side_convex M i) (four M i) (project_inj M i) (projected_cover M i)
  rw [wall_eq]
  change physical M '' side M i = _
  rw [h]
  exact (physical_blend M).tiles _ _

#print axioms strip_image
end Block
end TriangleTree.Book.Jacket
