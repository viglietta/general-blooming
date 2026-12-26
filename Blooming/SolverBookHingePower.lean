import SolverBookHingeMetric
import SolverBookHingePair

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

open Growth Growth.Cover Output Set
open TriangleTree.Blade.Joint (Corner)
open Joint (endVal)
set_option synthInstance.maxHeartbeats 100000

open Real

namespace Station
variable {U : Station μ} {P : Point} {z : ℝ}

theorem binary (a : U.Released z P) (e : U.B = none) : z = 0 ∨ z = 1 := by
  obtain ⟨_,v,X,h,rfl⟩ := a
  have c : Part U.M.K none μ X U.tag := by rw [← e]; exact h
  unfold Height at v
  cases l : U.tag with
  | none =>
    rw [l] at c v
    change X.2.2*thickness μ = z*thickness μ at v
    rw [← mul_right_cancel₀ U.M.positive.ne' v]
    rcases c with ⟨_,w⟩|⟨_,w,_⟩
    · exact w
    cases w
  | some k =>
    rw [l] at v
    rcases k with ⟨b,i⟩
    have m : (trace U.M.K (thickness μ) X (some (b,i)) 0).2.2 = endVal b * thickness μ := by
      cases b <;> simp [trace,swing,cross,SaddleShell.pose,endVal]
    rw [mul_right_cancel₀ U.M.positive.ne' (v.symm.trans m)]
    cases b <;> simp [endVal]

end Station

namespace Template.Track
variable {M : Template I} {f : M.Fits μ} {D : Track I}
  {P Q : Point} {p q : ℝ}

structure Powered (D : Track I) (M : Template I) (f : M.Fits μ) extends Validated D M f where
  first : Strong μ M.φ θ
  second : ∀ i, Strong μ (M.ψ i) (ψ i)
  third : ∀ j, Strong μ (M.χ j) (χ j)

namespace Powered
variable (h : Powered D M f)
include h

theorem row_sep (i : A I) :
    ∃ t, thickness μ/2 ≤ t ∧ Layers (D.U i) (fun p => D.row M f p i) (thickness μ) t := by
  rcases h.order with e|e
  · refine ⟨_,h.second i,?_⟩
    have y : (fun p => D.row M f p i) = rear (M.wrap f).L ((M.wrap f).rows i)
        ((M.wrap f).left.atEdge i) 0 false D.L (D.U i) := by
      funext p
      have x : D.west M f p = D.L := by
        rw [Track.west,e]
        exact (M.spineArm f).rest p
      rw [Track.row,x]
    rw [y]
    exact (M.rowArm f i).height (h.row i)
  have c := h.row i
  rw [e] at c
  exact ⟨_,h.first,(M.rowArm f i).flat c (D.bias_west M f) h.left_layers⟩

theorem cross_cost (i : A I)
    (u : p = 0 ∨ p = 1) (v : q = 0 ∨ q = 1)
    (a : Height P p (thickness μ)) (b : Height Q q (thickness μ))
    (x : 0 ≤ gate ((M.wrap f).L.K ((M.wrap f).left.atEdge i)) (thickness μ) P)
    (y : 0 ≤ gate (((M.wrap f).rows i).K 0) (thickness μ) Q) :
    Cost μ (M.L.E.f P) ((M.row i).E.f Q)
      ((D.west M f p).f P) ((D.row M f q i).f Q) := by
  have g := (M.rowArm f i).cost (h.links.west i) (h.row i) (h.second i) b x y
  rcases eq_or_ne p q with e|n
  · subst p
    right; right
    unfold Track.row HingeTurn.rear
    rw [flat_metric (D.bias_west M f)]
    exact g
  rcases h.order with e|e
  · have k (p : ℝ) : D.west M f p = D.L := by
      rw [Track.west,e]
      exact (M.spineArm f).rest p
    rw [Track.row,k,k]
    exact .inr (.inr g)
  have c := h.row i
  rw [e] at c
  have d := (M.rowArm f i).flat c (D.bias_west M f) h.left_layers q Q b
  rw [c.flat] at d
  exact .inl (distinct_height u v n h.first (h.left_layers p P a) d)

#print axioms cross_cost
#print axioms row_sep
end Powered
end Template.Track
end TriangleTree.Book.Jacket
