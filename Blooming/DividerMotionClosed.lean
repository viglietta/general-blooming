import DividerMotionSolid
import DividerSpineShell
import DividerPhaseComplete

noncomputable section
namespace FreeNet.Distributed
open SaddleShell SaddleShell.DividerMotion Metric Set Real
open scoped Classical

namespace DividerTree.Slabs.Actual
variable {q : ℕ} {B : Type} {μ t : ℝ} {m : B → Support q}
  {T : Tree (Panel q B) μ t} (X : Actual m T)

structure ClosedGeometry : Prop where
  ball : ∃ b : closedBall center3 (1/2) ≃ₜ T.solid,
    ∃ s : sphere center3 (1/2) ≃ₜ T.skin,
    ∀ P, (s P : Point) = (b ⟨P.1,sphere_subset_closedBall P.2⟩ : Point)
  exterior : (⋃ d, X.polygon d) = T.skin
  strict : X.StrictDrawing
  faces : ∀ d, Convex ℝ (X.polygon d) ∧ PlanarFace (X.polygon d) ∧
    HasTriangle (X.polygon d) ∧ (vertices (X.polygon d)).Finite ∧
    X.polygon d = convexHull ℝ (vertices (X.polygon d))
  twelve : ∀ d, (vertices (X.polygon d)).ncard ≤ 12
  valence : ∀ P, {d | P ∈ X.polygon d}.Finite ∧ {d | P ∈ X.polygon d}.ncard ≤ 4
  genuine : ∀ d e, d ≠ e → (X.polygon d ∩ X.polygon e).Nonempty →
    ¬PlanarFace (X.polygon d ∪ X.polygon e)
  retained : ∀ d e, X.layout.Adj d e → Cuts.Segment (X.polygon d ∩ X.polygon e) ∧
    ¬PlanarFace (X.polygon d ∪ X.polygon e)

end DividerTree.Slabs.Actual

namespace Twelve.Scheme
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 512
variable {n : ℕ} {I : SingleCut.Instance n} {r D μ δ ε : ℝ}
    {Z : Scheme I} {S : Scale I r D}
namespace Launch.Track
variable {L : Z.Launch S} (T : L.Track) (g : T.A.build.Good μ L.η δ)

theorem ball (h : L.σ ≤ π/3) :
    ∃ b : closedBall center3 (1/2) ≃ₜ g.tree.solid,
      ∃ s : sphere center3 (1/2) ≃ₜ g.tree.skin,
      ∀ P, (s P : Point) = (b ⟨P.1,sphere_subset_closedBall P.2⟩ : Point) :=
  g.ball (T.start_safe h) T.A.complete

theorem geometry (h : L.σ ≤ π/3) : (T.shell g).ClosedGeometry where
  ball := T.ball g h
  exterior := (T.shell g).all_skin
  strict := T.strict g h
  faces := (T.shell g).faces g.physical
  twelve := T.twelve g
  valence := (T.shell g).valence g.physical (T.folded g h)
  genuine _ _ := (T.shell g).genuine g.physical (T.folded g h)
  retained _ _ := (T.shell g).retained g.physical (T.folded g h)

end Launch.Track

theorem closed_shell (Z : Scheme I) (S : Scale I r D) (he : 0 < ε) (hd : 0 < δ) :
    ∃ L : Z.Launch S, L.σ ≤ ε ∧ L.σ ≤ π/3 ∧
    ∃ T : L.Track, ∃ μ, ∃ g : T.A.build.Good μ L.η δ,
      let X := T.shell g
      X.ClosedGeometry ∧
      Fintype.card X.layout.Face ≤ 14 * (1 + 2*groups I + Fintype.card (Blade I)) ∧
      (I.canReverse → X.ExactBloom) := by
  obtain ⟨L,a,b,T,μ,g,_⟩ := Z.realize S he hd
  exact ⟨L,a,b,T,μ,g,T.geometry g b,T.linear g,T.bloom g⟩

#print axioms Launch.Track.ball
#print axioms Launch.Track.geometry
#print axioms closed_shell
end Twelve.Scheme
end FreeNet.Distributed
