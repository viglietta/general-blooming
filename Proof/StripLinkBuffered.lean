import StripLinkSamples

noncomputable section
namespace FreeNet.Distributed.Twelve.Hinge
open SaddleKin SaddleMount SaddleMount.DividerPose DividerTree DividerSpine
open SaddleShell
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {U : Type} [TopologicalSpace U]

variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ}
  {Z : Scheme I} {S : Scale I r D} {u : U} {a : Angles I}

open Travel
theorem buffered {P : Pose I} {B : Board Z r} {T : ℕ → ℝ} (ready : ∀ l k, (P.scene B l k).Ready D T)
    (f : Blade I → SaddlePolygon.Point → Point)
    (aff : ∀ b, AffineBlade (f b))
    (near : ∀ b x, ‖x‖ ≤ GuardChord.reach r → gap (f b x) (P.put B b x) ≤ r^51)
    (clear : ∀ l k, ∀ x ∈ convexHull ℝ (B.generators (.inl l)), ∀ y ∈ convexHull ℝ (B.generators (.inr k)),
      f (.inl l) x ≠ f (.inr k) y) :
    P.Buffered B := by
  let G : P.Shadow B := {
    put := fun i x => Frame.xyz (f i x)
    linear := by
      intro b p q v a
      rw [aff b]
      rfl
    nearL := by
      intro l k X hX
      exact near_left (B:=B) (P:=P) l k X _ (near (.inl l) (P.testL B l k X) (samples (ready l k) X hX).1)
    nearR := by
      intro l k X hX
      exact near_right (B:=B) (P:=P) l k X _ (near (.inr k) (P.testR B l k X) (samples (ready l k) X hX).2) }
  apply G.buffered
  intro l k x hx y hy e
  exact clear l k x hx y hy (congrArg coords e)

end FreeNet.Distributed.Twelve.Hinge
end
