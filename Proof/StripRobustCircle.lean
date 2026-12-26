import StripInsetBoard
import DividerFilmExit

noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleMount SaddleMount.GuardChord SaddlePolygon
open scoped Classical
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r : ℝ}

namespace Front
variable {D : ℝ} (Z : Scheme I) (S : Scale I r D)
  {U : Type} [TopologicalSpace U] [PreconnectedSpace U]
  (A : U → Angles I) (b : U → Spins I)

theorem shadow_trapped (hD : RoomFor I D)
    (hc : Continuous b) (cir : ∀ x, (rig Z S).circle (b x))
    (hsn : ∀ j < 2*groups I, Continuous fun x => (A x).sn j)
    (hcs : ∀ j < 2*groups I, Continuous fun x => (A x).cs j)
    (safe : ∀ x, let d := rig Z S
      let P := (A x).pose Z S (d.decodeA (b x))
      d.working (b x) → P.Closed r D → P.Buffered (Z.board S))
    {s : U} (hs : b s = (rig Z S).angles (home I)) (ha : ((A s).pose Z S (home I)).Closed r D)
    (no : ¬ I.canReverse) (t : U) :
    (rig Z S).inner (b t) ∧ ((A t).pose Z S ((rig Z S).decodeA (b t))).Open r D := by
  let d := rig Z S
  let p := d.decodeA ∘ b
  let P := fun x => (A x).pose Z S (p x)
  obtain ⟨cl,op⟩ := support_domains Z S A hsn hcs p
  have base := (home_inside I).closed
  have init := d.signal_cancel (a:=home I)
    (fun i => (signal_all base.1 base.2.1 base.2.2 i).trans (by norm_num))
  have origin : p s = home I := by unfold p; rw [Function.comp_apply,hs]; exact init.2
  by_contra out
  apply no
  apply (Twelve.reach I).mp
  apply escape (padded I) (selector I) (marked I)
    (GuardPadding.simple (ForkTransfer.G I) _ _ (ForkTransfer.hs I))
    (GuardPadding.certificate (ForkTransfer.G I) _ _ (key := Distributed.key I) (key_complete I))
    (d.decode_cont.comp hc) ((d.closed_working.preimage hc).inter cl) ((d.open_inner.preimage hc).inter op)
    _ _ _ _ (s:=s) (t:=t) _ _ out
  · intro x h
    exact ⟨⟨fun i => (h.1.1 i).le,Interior.closed h.1.2⟩,
      fun i => ⟨(h.2.1 i).1.le,(h.2.1 i).2.le⟩, fun i => ⟨(h.2.2 i).1.le,(h.2.2 i).2.le⟩⟩
  · exact fun _ h => h.1.2
  · intro x h leave inside
    have prep := (A x).prepared Z S hD (p x) h.1.2 h.2
    exact leave ⟨⟨d.front_boundary (cir x) h.1.1 h.1.2,inside⟩,Pose.Buffered.internal prep h.2 (safe x h.1 h.2)⟩
  · intro x h
    exact Pose.Buffered.logic ((A x).prepared Z S hD (p x) h.1.2 h.2) (safe x h.1 h.2) (fun _ => rfl) (fun _ => rfl)
  · change d.working (b s) ∧ (P s).Closed r D
    refine ⟨⟨by rw [hs]; exact init.1,show ClosedBox (p s) from origin.symm ▸ base⟩,?_⟩
    unfold P
    rw [origin]
    exact ha
  · change Completes (bits (p s)) _
    rw [origin]
    exact home_done I

#print axioms shadow_trapped
end Front
end FreeNet.Distributed.Twelve
end
