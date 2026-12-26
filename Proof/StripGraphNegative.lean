import StripGraphEnd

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

namespace Redirect
open Travel SaddleShell.ActualFaces
open SaddleMount.Strip.Positive (CoordsFit)
variable [PreconnectedSpace U] {R M B δ : ℝ}

theorem lower (F : Redirect Z S (rest I) u) (hD : RoomFor I D)
    (h : F.Budget R B δ)
    (fit : CoordsFit Z S M)
    (wide : M + 9*GuardChord.reach r + 2*((groups I : ℝ)+1)*B ≤ R)
    (fine : 2*((groups I : ℝ)+1)*δ ≤ r^51/2)
    (C : Blade I → Set Point) (cv : ∀ b, Convex ℝ (C b)) (plane : ∀ b, PlanarFace (C b))
    (near : ∀ b, ∀ x ∈ Graph.vertices Z S b,
      ∃ y ∈ C b, gap (Z.spatial S (Front.dial r (Twelve.home I)) (.inr b) x) y ≤ r^142)
    (clear : ∀ t l k, ∀ x ∈ relativeInterior (C (.inl l)), ∀ y ∈ relativeInterior (C (.inr k)),
      (F.sheet (.inr (.inl l))).f t x ≠ (F.sheet (.inr (.inr k))).f t y)
    (t : U) {f : Point → ℝ} (lin : Line f)
    (land : let b : Blade I := .inl Z.D.leftHub
      ∀ x ∈ C b, f (F.localPose t b x) = 0)
    (target : ∀ p, rad p ≤ M+9*GuardChord.reach r+1+2*B →
      f p = 0 → Q (1/r^3) (r^10) (Frame.xyz p) ≤ 1/2) : I.canReverse := by
  have v := fun b => Graph.mark Z S (rest I) b (cv b) (plane b)
    (by simp_rw [Graph.same];exact near b)
  choose m g inside close using v
  let G : F.Survey := {
    mark := m
    affine := g
    near := fun b x hx => F.from_budget h fine
      ((add_le_add_left (Graph.radius Z S fit b x hx) _).trans wide) (close b x hx)
    clear := fun T l k x hx y hy => clear T l k _ (inside _ x hx) _ (inside _ y hy) }
  apply G.necessary hD (rest_closed Z S _) t
  let b : Blade I := .inl Z.D.leftHub
  have endOn := stationary (F:=F) t b (g b) (inside b) lin land
  apply target _ _ endOn
  have hr : ‖((0,0) : Graph.XY)‖ ≤ GuardChord.reach r := by
    simp only [Prod.norm_def,norm_zero,max_self]
    linarith only [GuardChord.reach_big S.left.toSmall]
  apply (last_radius h t _).trans
  have p := Graph.radius Z S fit b _ hr
  have e := close b _ hr
  have z := bound (m b (0,0)) (folded Z S (rest I) b (0,0))
  change rad (m b (0,0)) + 2*B ≤ _
  linarith only [p,e,z,S.left.drop 51 0]

#print axioms lower
end Redirect
end FreeNet.Distributed.Twelve.Hinge
end
