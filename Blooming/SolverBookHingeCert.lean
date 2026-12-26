import SolverBookHingeLocal
import SolverBookHingeTrack

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample Layout Spread
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {k : ℕ} {I : SingleCut.Instance k} {μ : ℝ}
open HingeTurn

namespace Template.Track
variable (D : Track I) (M : Template I) (f : M.Fits μ)
open Real

structure Validated (D : Track I) (M : Template I) (f : M.Fits μ) where
  θ : ℝ
  ψ : A I → ℝ
  χ : B I → ℝ
  links : M.Bonded f D
  spine : Turns M.R.E D.L ((M.wrap f).R.K (M.wrap f).right.base)
    ((M.wrap f).L.K (M.wrap f).left.base) false θ
  row : ∀ i, Turns D.L (D.U i) ((M.wrap f).L.K ((M.wrap f).left.atEdge i))
    (((M.wrap f).rows i).K 0) true (ψ i)
  col : ∀ j, Turns M.R.E (D.V j) ((M.wrap f).R.K ((M.wrap f).right.atEdge j))
    (((M.wrap f).cols j).K 0) false (χ j)
  base : Valid (offset μ M.φ) (thickness μ) θ
  west : ∀ i, Valid (offset μ (M.ψ i)) (thickness μ) (ψ i)
  east : ∀ j, Valid (offset μ (M.χ j)) (thickness μ) (χ j)
  order : D.L = M.L.E ∨ ∀ i, ψ i = π

namespace Validated
variable {D M f} (h : Validated D M f)
    {P Q : Point} {p q : ℝ}

def lift := spread (offset μ M.φ) (thickness μ) h.θ

theorem positive : 0 < h.lift := h.base.margin

theorem left_layers : Layers D.L (D.west M f) (thickness μ) h.lift :=
  (M.spineArm f).height h.spine

include h

theorem row_layers (i : A I) :
    ∃ t > 0, Layers (D.U i) (fun p => D.row M f p i) (thickness μ) t := by
  rcases h.order with e|e
  · refine ⟨_,(h.west i).margin,?_⟩
    have k (p : ℝ) : D.west M f p = D.L := by
      rw [Track.west,e]
      exact (M.spineArm f).rest p
    have y : (fun p => D.row M f p i) = rear (M.wrap f).L ((M.wrap f).rows i)
        ((M.wrap f).left.atEdge i) 0 false D.L (D.U i) := by
      funext p
      rw [Track.row,k]
    rw [y]
    exact (M.rowArm f i).height (h.row i)
  have c := h.row i
  rw [e] at c
  exact ⟨_,h.positive,(M.rowArm f i).flat c (D.bias_west M f) h.left_layers⟩

theorem col_layers (j : B I) :
    ∃ t > 0, Layers (D.V j) (fun p => D.col M f p j) (thickness μ) t :=
  ⟨_,(h.east j).margin,(M.colArm f j).height (h.col j)⟩

theorem row_meet (i : A I)
    (a : Height P p (thickness μ)) (b : Height Q q (thickness μ))
    (x : 0 ≤ gate ((M.wrap f).L.K ((M.wrap f).left.atEdge i)) (thickness μ) P)
    (y : 0 ≤ gate (((M.wrap f).rows i).K 0) (thickness μ) Q)
    (z : (D.west M f p).f P = (D.row M f q i).f Q) :
    M.L.E.f P = (M.row i).E.f Q := by
  rcases h.order with e|e
  · have k (p : ℝ) : D.west M f p = D.L := by
      rw [Track.west,e]
      exact (M.spineArm f).rest p
    rw [Track.row,k,k] at z
    exact (M.rowArm f i).unroll (h.links.west i) (h.row i) (h.west i) a b x y z
  have c := h.row i
  have v := h.west i
  rw [e] at c v
  exact (M.rowArm f i).across (h.links.west i) c v (D.bias_west M f)
    h.positive h.left_layers a b x y z

#print axioms row_layers
#print axioms col_layers
#print axioms row_meet
end Validated
end Template.Track
end TriangleTree.Book.Jacket
