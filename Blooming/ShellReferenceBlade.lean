import ShellReferenceModel
import PolygonOrthoFit

noncomputable section

namespace SaddleShell.LeafRef

theorem min_count {n : ℕ} {K : Fin (n+1) → Side} {μ : ℝ} (A : Corners K μ) : 2 ≤ n := by
  have h1 : (A.left 0).val ≠ 0 := fun h => (A.l 0).different (Fin.ext h).symm
  have h2 : (A.right 0).val ≠ 0 := fun h => (A.r 0).different (Fin.ext h).symm
  have h3 : (A.left 0).val ≠ (A.right 0).val := fun h => A.distinct 0 (Fin.ext h)
  omega

end SaddleShell.LeafRef
namespace SaddlePolygon.Ortho
open Boundary FreeNet SaddleKin
open SaddleShell (Panel Model Ports)

variable {E V : Type} [Fintype E] [Fintype V] {μ : ℝ}
  (H : Ports (Pin E V)) (G : Network E V) (j₀ : V) (i : Pin E V)
  (P : Outline (onLeaf G j₀ i)) (m : (bladePoly G j₀ i P).Margin μ)
  (s : (bladePoly G j₀ i P).Vertex → ℝ) (hs : ∀ j, |s j| ≤ 3*μ^10/μ)
  (t : ℝ) (size : Panel.Sized (leafSides G j₀ i P s) μ t) (a : E → Bool)

def leafModel : Model (H.block (some i)) μ :=
  SaddleShell.LeafRef.model H i
    (SaddleShell.LeafRef.min_count (leafCorners G j₀ i P m s))
    (leafSides G j₀ i P s) ((bladePoly G j₀ i P).namedPanel _ m s hs)
    (leafCorners G j₀ i P m s) (fun _ => rfl) (fun _ => rfl) t size
    (setAngle i (incl (advance (G.start a)) i))

theorem leafModel_attach (u p : ℝ) :
    (leafModel H G j₀ i P m s hs t size a).outline.edge 0 u p = H.attach i u p :=
  SaddleShell.LeafRef.model_attach _ _ _ _ _ _ _ _ _ _ _ _ _

theorem leafModel_front :
    (leafModel H G j₀ i P m s hs t size a).front =
      front G j₀ ((rig E V).angles (G.start a)) i := by
  rw [← fitted_front G j₀ i P s a]
  let M := leafModel H G j₀ i P m s hs t size a
  change M.physical '' {v : Pt | v ∈ SaddleShell.cell M.K ∧ v.2.2 = 0} =
    M.E.f '' {v : Pt | v ∈ SaddleShell.cell M.K ∧ v.2.2 = 0}
  apply Set.image_congr
  intro Z hz
  change M.E.f (SaddleShell.placed t Z) = M.E.f Z
  apply congrArg M.E.f
  exact Prod.ext rfl (Prod.ext rfl (by
    change Z.2.2*t = Z.2.2
    rw [show Z.2.2 = 0 from hz.2,zero_mul]))

theorem leafModel_mark (r : (basePoly E V).Margin μ) (z : (basePoly E V).Vertex → ℝ)
    (u : ℝ) :
    (leafModel H G j₀ i P m s hs t size a).mark 0 u 0 =
      (base E V).place.f (((basePoly E V).namedCorners (baseStart none) r z).edge
        (baseIndex (some i)) u 0) := by
  rw [← common_front G j₀ i P m r s z (advance (G.start a)) u]
  change (setAngle i (incl (advance (G.start a)) i)).f
    (SaddleShell.placed t ((leafCorners G j₀ i P m s).edge 0 u 0)) = _
  simp [SaddleShell.placed,SaddleShell.Corners.edge]

end SaddlePolygon.Ortho
end
