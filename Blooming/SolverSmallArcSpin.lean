import SolverSmallArcCompact
import SolverBookSwing

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

namespace SweepTest
open SaddleShell (Point)
variable {J ι : Type}

open Real
variable {φ θ x y : ℝ}

def spine (φ : ℝ) : Window :=
  ⟨1,⟨0,1,0⟩,⟨cos φ - 1,0,1⟩,⟨1,0,0⟩⟩

theorem spine_accept (a : 0 ≤ φ) (h : θ ∈ Set.Icc φ π) :
    (spine φ).allows (sin θ) (1 - cos θ) := by
  simp only [spine,Window.allows,Half.read]
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [sin_sq_add_cos_sq θ]
  · simpa using sin_nonneg_of_nonneg_of_le_pi (a.trans h.1) h.2
  · linarith only [cos_le_cos_of_nonneg_of_le_pi a h.2 h.1]
  · simp

theorem spine_recover (a : 0 ≤ φ) (b : φ ≤ π) (h : (spine φ).allows x y) :
    ∃ θ ∈ Set.Icc φ π, sin θ = x ∧ 1 - cos θ = y := by
  simp only [spine,Window.allows,Half.read] at h
  have e : 1 - (1-y)^2 = x^2 := by linarith only [h.1]
  have r : -1 ≤ 1-y := by nlinarith only [e,sq_nonneg x]
  have t : 1-y ≤ 1 := by nlinarith only [e,sq_nonneg x]
  have v : φ ≤ arccos (1-y) := by
    have w := arccos_le_arccos (show 1-y ≤ cos φ by linarith only [h.2.2.1])
    rwa [arccos_cos a b] at w
  refine ⟨_,⟨v,arccos_le_pi _⟩,?_,?_⟩
  · rw [sin_arccos,e,Real.sqrt_sq (by linarith only [h.2.1] : 0 ≤ x)]
  rw [cos_arccos r t]
  ring

theorem compact_spine (a : 0 ≤ φ) (b : φ ≤ π) : IsCompact (domain (spine φ)) := by
  have e : domain (spine φ) = (fun θ => (sin θ, 1 - cos θ)) '' Set.Icc φ π := by
    ext z
    constructor
    · intro h
      obtain ⟨θ,k,l,m⟩ := spine_recover a b h
      exact ⟨θ,k,Prod.ext l m⟩
    rintro ⟨θ,k,rfl⟩
    exact spine_accept a k
  rw [e]
  exact isCompact_Icc.image (continuous_sin.prodMk (continuous_const.sub continuous_cos))

#print axioms compact_spine

end SweepTest
end TriangleTree.SmallTest
