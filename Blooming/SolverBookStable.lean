import SolverBookOutputWriter
import SolverBookWeights
import SolverWingCarry
import ExplicitMotion

noncomputable section
namespace TriangleTree.Book.Output
open FiniteDrawing
open SaddleShell (Point Placement ContactPolicy sqDist)
open FanSample.Deck (vertices atPoint_mem weights_of_hull)
open Crossing (transport placed)
open scoped Classical
set_option maxHeartbeats 155000
variable {ι : Type} {f g m : ι → Face} {R : ℝ → ι → Placement}

theorem polygon_data (f g : ι → Face) (i : ι) :
    polygon (data f g) i = convexHull ℝ (vertices (f i)) := by
  unfold polygon
  congr 1
  ext p
  simp [data,row,vertices]

structure Stable (m : ι → Face) (R : ℝ → ι → Placement) : Prop where
  cont : ∀ i, Continuous fun x : ℝ × Point => (R x.1 i).f x.2
  contacts : ∀ i j, ∀ p ∈ convexHull ℝ (vertices (m i)), ∀ q ∈ convexHull ℝ (vertices (m j)),
    ∀ s t : ℝ, (R s i).f p = (R s j).f q → (R t i).f p = (R t j).f q

namespace Stable
variable (R : ℝ → ι → Placement)

def move (i : ι) (p : Point) (t : ℝ) :=
  (R (t/4) i).f (Function.invFun (R 0 i).f p)

theorem pull (i : ι) (p : Point) (t : ℝ) :
    move R i ((R 0 i).f p) t = (R (t/4) i).f p := by
  rw [move, Function.leftInverse_invFun (R 0 i).injective p]

variable {R} (a : ∀ i, f i = transport (R 0 i) (m i)) (h : Stable m R)
include a

theorem material (i : ι) {p : Point} (u : p ∈ polygon (data f g) i) :
    ∃ x ∈ convexHull ℝ (vertices (m i)), (R 0 i).f x = p := by
  rw [polygon_data,a] at u
  obtain ⟨w,⟨b,c,d⟩,e⟩ := weights_of_hull u
  exact ⟨(m i).atPoint w,atPoint_mem _ b c d,(placed _ _ _).symm.trans e.symm⟩

theorem start (i : ι) (p : Point) (u : p ∈ polygon (data f g) i) :
    move R i p 0 = p := by
  obtain ⟨x,_,rfl⟩ := material a i u
  rw [pull,zero_div]

include h in
theorem retain (i j : ι) {p q : Point} (u : p ∈ polygon (data f g) i)
    (v : q ∈ polygon (data f g) j) {s t : ℝ} (e : move R i p s = move R j q s) :
    move R i p t = move R j q t := by
  obtain ⟨x,m,rfl⟩ := material a i u
  obtain ⟨y,n,rfl⟩ := material a j v
  rw [pull,pull] at e ⊢
  exact h.contacts i j x m y n _ _ e

#print axioms material
#print axioms retain
end Stable
end TriangleTree.Book.Output
