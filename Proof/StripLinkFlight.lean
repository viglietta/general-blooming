import StripLinkLift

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
variable (F : Redirect Z S a u)

def flight : Flight Z S U where
  base p := F.hold (.inl p)
  leaf i := F.hold (.inr i)
  keeps s i := F.fixed (i:=.inl (before s i)) (j:=.inl (some (s,i))) ⟨s,i,rfl,rfl⟩
  pins b := F.fixed (i:=.inl (Z.D.mount b)) (j:=.inr b) rfl

theorem start : (F.flight).starts a u := by
  constructor
  · intro i p
    simp only [flight,hold,place,Homeomorph.trans_apply,F.at_home,frameAt,Sum.elim_inl,
      Sum.elim_inr,leafAt,Carrier.thenDo,Carrier.turn_applies]
  · intro s i p
    simp only [flight,hold,place,Homeomorph.trans_apply,F.at_home,frameAt,Sum.elim_inl]
    rcases p with ⟨x,y,z⟩
    change (plateAt Z S a (some (s,i))).f (coords ⟨x,y,z⟩) = _
    rw [ref,assemble,Axis.act,ref]
    rfl


theorem root (t : U) (p : Point) : F.flight.root.f t p = (F.sheet (.inl none)).f t p := by
  change (F.spine none).f t ((plateAt Z S a none).f p) = _
  rw [spine,carried]
  rfl

end Redirect
end FreeNet.Distributed.Twelve.Hinge
end
