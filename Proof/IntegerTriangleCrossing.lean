import IntegerTriangleWeights
import SolverFanGapNominal
import SolverFanValenceWalls
noncomputable section
namespace TriangleTree.Book.Jacket.Repaired
open Set Relation Growth Growth.Cover Output Casing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
open Clear.Order.Layout (Tile)
open Blade.Joint (Corner)
open SaddleShell SaddleMount.TrianglePair.Flip
open TriangleTree.Deform
open scoped Classical
set_option maxHeartbeats 390000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {n : ℕ} {μ : ℝ} (M : Profile n μ) (i : Fin (n+1))
open Block (mark span along span_pos)

theorem trapezoid :
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s + t = 1 ∧
    s • mark M i 0 0 + t • mark M i 1 1 =
      s • mark M i 1 0 + t • mark M i 0 1 := by
  have a : (0:ℝ) ∈ UnitRange := ⟨le_rfl,zero_le_one⟩
  have b : (1:ℝ) ∈ UnitRange := ⟨zero_le_one,le_rfl⟩
  have l := span_pos M i a
  have r := span_pos M i b
  let s := span M i 1 / (span M i 1 + span M i 0)
  let t := span M i 0 / (span M i 1 + span M i 0)
  have hs : 0 < s := div_pos r (add_pos r l)
  have ht : 0 < t := div_pos l (add_pos r l)
  have u : s+t = 1 := by unfold s t; rw [← add_div,div_self (add_pos r l).ne']
  refine ⟨s,t,hs,ht,u,?_⟩
  unfold mark
  rw [← Block.physical_blend M s t u,← Block.physical_blend M s t u]
  apply congrArg (Block.physical M)
  apply Block.project_inj M i
  · exact Block.side_convex M i (along M i a a) (along M i b b) hs.le ht.le u
  · exact Block.side_convex M i (along M i b a) (along M i a b) hs.le ht.le u
  rw [Block.project_blend M i s t u,Block.project_blend M i s t u,
    Block.projected M i 0 a,Block.projected M i 1 b,Block.projected M i 1 a,Block.projected M i 0 b]
  refine Prod.ext ?_ (Prod.ext rfl rfl)
  change s*(0*span M i 0)+t*(1*span M i 1) = s*(1*span M i 0)+t*(0*span M i 1)
  unfold s t
  ring

variable {α : Type} {p : α → Point}

theorem by_strip {a b c d : α}
    (l : p a = (Block.strip M i 0).apex)
    (r : p b = (Block.strip M i 0).lo)
    (h : p c = (Block.strip M i 0).hi)
    (g : p d = (Block.strip M i 1).hi) :
    Nonempty (Cross a b c d p) := by
  obtain ⟨s,t,k,v,w,e⟩ := trapezoid M i
  refine ⟨s,t,k,v,w,?_⟩
  rw [l,r,h,g]
  exact e

variable {k : ℕ} {I : SingleCut.Instance k} (C : Casing I μ)

def Diagonals (p : Site I → Point) (u : Outer I) :=
  Cross (false,rimIDs I u false) (false,rimIDs I u true)
    (true,rimIDs I u true) (true,rimIDs I u false) p

theorem diagonals (a : C.Closed) (u : Outer I) :
    Nonempty (Diagonals C.position u) := by
  have r : ∃ (n : ℕ) (M : Profile n μ) (i : Fin (n+1)), C.rim u = Block.strip M i := by
    rcases u with ((i|j)|(i|j))|(i|j)
    · exact ⟨_,C.rows i.1,Border.turn i.2,rfl⟩
    · exact ⟨_,C.cols j.1,Border.turn j.2,rfl⟩
    · exact ⟨_,C.rows i,Fin.last _,rfl⟩
    · exact ⟨_,C.cols j,Fin.last _,rfl⟩
    · exact ⟨_,C.L,Border.left i,rfl⟩
    exact ⟨_,C.R,Border.right j,rfl⟩
  obtain ⟨_,M,i,e⟩ := r
  have g := C.read_rim a u
  rw [e] at g
  exact by_strip M i (p:=C.position) (g 0 .apex) (g 0 .lo) (g 0 .hi) (g 1 .hi)

#print axioms diagonals

end TriangleTree.Book.Jacket.Repaired
end
