import StripAttempt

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

namespace Attempts
open Travel SaddleShell.DividerMotion SaddleShell.ActualFaces
open SaddleMount.Strip.Positive (CoordsFit)
variable {m R M ε : ℝ}

structure Budget (Z : Scheme I) (S : Scale I r D) (m R M ε : ℝ) : Prop where
  room : RoomFor I D
  positive : 0 < m
  small : 4*ε ≤ m
  ep : 0 ≤ ε
  mh : 0 ≤ M
  rp : 0 ≤ R
  fit : CoordsFit Z S M
  wide : M + 9*GuardChord.reach r + 2*((groups I : ℝ)+1)*(M+ε) ≤ R
  fine : 2*((groups I : ℝ)+1)*Align.allowance ε m R M ≤ r^51/2

def Landing (r M ε : ℝ) (g : Point → ℝ) : Prop :=
  ∀ p, rad p ≤ M+9*GuardChord.reach r+1+2*(M+ε) →
    g p = 0 → Q (1/r^3) (r^10) (Frame.xyz p) ≤ 1/2

namespace Sheets
variable {A : Tile I → Original} {v : U} {g : Point → ℝ} (F : Sheets Z A u v g)
include F

theorem necessary [PreconnectedSpace U]
    (k : Budget Z S m R M ε) (h : Pins Z S A m M ε) (near : Near Z S A)
    (cv : ∀ i, Convex ℝ (A i).front) (plane : ∀ i, PlanarFace (A i).front)
    (lin : Line g) (endAt : Landing r M ε g) : I.canReverse := by
  obtain ⟨G,e,w⟩ := (F.matchesAt h).redirect k.positive k.small k.ep k.mh k.rp
  change G.sheet = F.hold at e
  refine G.lower k.room w k.fit k.wide k.fine (fun b => (A (.inr b)).front)
    (fun b => cv _) (fun b => plane _) near ?_ v lin ?_ endAt
  · intro t l j x hx y hy
    rw [e,F.agrees _ t (member hx),F.agrees _ t (member hy)]
    exact F.clear t l j _ hx _ hy
  · intro b x hx
    have r0 : ∀ p, G.flight.root.f v p = p := by
      intro p
      rw [G.root,e,F.returns]
    have r1 (p : Point) : (G.flight.root.f v).symm p = p := by
      apply (G.flight.root.f v).injective
      rw [Homeomorph.apply_symm_apply,r0]
    rw [Redirect.localPose,Homeomorph.trans_apply,r1,e,F.agrees _ v hx]
    exact F.flat _ _ hx

#print axioms necessary
end Sheets
end Attempts
end FreeNet.Distributed.Twelve.Hinge
end
