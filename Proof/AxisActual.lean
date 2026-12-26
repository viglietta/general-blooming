import AxisHub
import SolverFanBallAnchors

noncomputable section
namespace TriangleTree.Book.Jacket.Repaired
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FanSample Attach Comparisons Comparisons.Wing
open Clear.Order.Layout (build realized spine)
open Output Casing CutBook AxisChart
open SaddleShell (Point)
open SaddleKin (coords)
open scoped Classical
set_option maxHeartbeats 520000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {k : ℕ} (I : SingleCut.Instance k)


abbrev ref := TriangleTree.Book.Jacket.Grid.charted I
abbrev system := supports I (ref I).S (ref I).T

theorem aligned_of {μ R δ : ℝ} (src : TriangleTree.Book.Jacket.Grid.Source I R δ)
    (ang : src.φ = angle I) (f : src.model.Fits μ) (a : (src.model.wrap f).Closed) :
    let p := (src.model.wrap f).position
    ∃ A B X Y U W : ℝ, A < B ∧ 0 < Y ∧ 0 < W ∧
      Aligned I (forward (supports I src.S src.T) ∘ p) A B X Y U W := by
  let S := src.S
  let T := src.T
  let z := src.w
  let e := src.spine
  let G := supports I src.S src.T
  obtain ⟨h,l,r,w⟩ := src.front_axis f a
  have c := src.h
  have m : src.front (hubL I) =
      Crossing.transport (Clear.ambient S T (Front.dial R (home I)) src.φ (.inl none))
        (coverL I S T e.l e.u) := left_hub (F:=src.file) c.rows
  have n : src.front (hubR I) =
      Crossing.transport (Clear.ambient S T (Front.dial R (home I)) src.φ (.inr none))
        (coverR I S T e.l e.u) := right_hub (F:=src.file) c.cols
  rw [m] at w
  rw [n] at l h r
  obtain ⟨x,y,u,v⟩ := read_swing G (p:=topL I S) (vertex_on _ _ _ _)
    (same_side I S T).1 src.φ
  obtain ⟨x',y',u',v'⟩ := coords_tip G (p:=topR I T) (vertex_on _ _ _ _) (same_side I S T).2
  let d := Backbone.span (footL I S) (footR I T)
  refine ⟨e.l*d,e.u*d,x,y,x',y',mul_lt_mul_of_pos_right e.lt G.segment.positive,u,u',?_⟩
  constructor
  · exact (congrArg (forward G) l).trans (edge G e.l)
  · exact (congrArg (forward G) h).trans (edge G e.u)
  · rw [← ang]
    exact (congrArg (forward G) w).trans v
  · exact (congrArg (forward G) r).trans v'

theorem aligned {μ : ℝ} (f : (ref I).model.Fits μ) (a : ((ref I).model.wrap f).Closed) :
    let p := ((ref I).model.wrap f).position
    ∃ A B X Y U W : ℝ, A < B ∧ 0 < Y ∧ 0 < W ∧
      Aligned I (forward (system I) ∘ p) A B X Y U W :=
  aligned_of I (ref I) rfl f a

#print axioms aligned
end TriangleTree.Book.Jacket.Repaired
end
