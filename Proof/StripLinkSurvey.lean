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

namespace Redirect
open Travel
variable (F : Redirect Z S a u)

def localPose (t : U) (b : Blade I) :=
  ((F.sheet (.inr b)).f t).trans (F.flight.root.f t).symm

theorem local_rigid (t : U) (b : Blade I) : Rigid (F.localPose t b) :=
  fun p q => (rigid_inv (F.flight.root.rigid t) _ _).trans ((F.sheet (.inr b)).rigid t p q)

def folded (Z : Scheme I) (S : Scale I r D) (a : Angles I) (b : Blade I) (x : SaddlePolygon.Point) :=
  (leafAt Z S a b).f (coords (material Z S b x))

structure Survey where
  mark : Blade I → SaddlePolygon.Point → Point
  affine : ∀ b, AffineBlade (mark b)
  near : ∀ b x, ‖x‖ ≤ GuardChord.reach r → ∀ t,
    gap ((F.sheet (.inr b)).f t (mark b x))
      ((F.lift (.inr b)).f t (folded Z S a b x)) ≤ r^51
  clear : ∀ t l k, ∀ x ∈ Front.blade Z S (.inl l), ∀ y ∈ Front.blade Z S (.inr k),
    (F.sheet (.inr (.inl l))).f t (mark (.inl l) x) ≠ (F.sheet (.inr (.inr k))).f t (mark (.inr k) y)

theorem from_budget {R M δ : ℝ} (h : F.Budget R M δ)
    (d : 2*((groups I : ℝ)+1)*δ ≤ r^51/2)
    {b : Blade I} {x : SaddlePolygon.Point} {p : Point}
    (m : rad (folded Z S a b x) + 2*((groups I : ℝ)+1)*M ≤ R)
    (e : gap p (folded Z S a b x) ≤ r^51/2) (t : U) :
    gap ((F.sheet (.inr b)).f t p) ((F.lift (.inr b)).f t (folded Z S a b x)) ≤ r^51 := by
  apply (via _ ((F.sheet (.inr b)).f t (folded Z S a b x)) _).trans
  rw [preserve ((F.sheet (.inr b)).rigid t),swap ((F.sheet (.inr b)).f t _)]
  linarith only [e,h.blade t b _ m,d]

variable [PreconnectedSpace U] {F} (G : F.Survey)
include G

theorem Survey.compare (t : U) (b : Blade I) (x : SaddlePolygon.Point)
    (s : ‖x‖ ≤ GuardChord.reach r) :
    gap (F.localPose t b (G.mark b x))
      (Front.orbit Z S (F.flight.angles F.start t) (F.flight.tipRead t) b x) ≤ r^51 := by
  rw [← preserve (F.flight.root.rigid t),← F.flight.blade F.start,
    localPose,Homeomorph.trans_apply,Homeomorph.apply_symm_apply]
  exact G.near b x s t

end Redirect
end FreeNet.Distributed.Twelve.Hinge
end
