import DividerOrbit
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

omit [PreconnectedSpace U] in
theorem support_domains
    (hsn : ∀ j < 2*groups I, Continuous fun x => (A x).sn j)
    (hcs : ∀ j < 2*groups I, Continuous fun x => (A x).cs j)
    (p : U → Signals I) :
    IsClosed {x | ((A x).pose Z S (p x)).Closed r D} ∧
    IsOpen {x | ((A x).pose Z S (p x)).Open r D} := by
  apply Pose.regions
  · intro i
    simp only [Angles.pose,Angles.left,Angles.pL,Lever.pivotL]
    exact hsn _ (by omega)
  · intro i
    simp only [Angles.pose,Angles.left,Angles.pL,Lever.pivotL]
    exact hcs _ (by omega)
  · intro i
    simp only [Angles.pose,Angles.right,Angles.pR,Lever.pivotR]
    exact hsn _ (by omega)
  · intro i
    simp only [Angles.pose,Angles.right,Angles.pR,Lever.pivotR]
    exact hcs _ (by omega)

theorem trapped_from (hD : RoomFor I D)
    (hc : Continuous b) (cir : ∀ x, (rig Z S).circle (b x))
    (hsn : ∀ j < 2*groups I, Continuous fun x => (A x).sn j)
    (hcs : ∀ j < 2*groups I, Continuous fun x => (A x).cs j)
    (safe : ∀ x, (picture Z S (A x) (b x)).Safe)
    {s : U} (hs : b s = (rig Z S).angles (home I)) (ha : ((A s).pose Z S (home I)).Closed r D)
    (no : ¬ I.canReverse) (t : U) :
    (rig Z S).inner (b t) ∧ ((A t).pose Z S ((rig Z S).decodeA (b t))).Open r D := by
  let d := rig Z S
  let p := d.decodeA ∘ b
  let P := fun x => (A x).pose Z S (p x)
  obtain ⟨cl,op⟩ := support_domains Z S A hsn hcs p
  have ok (x : U) (h : d.working (b x)) : ((P x).picture (Z.board S)).Safe := by
    have q := safe x
    have e := agree Z S (A x) (p x)
    rw [show d.angles (p x) = b x from d.chart_cancel (cir x) h.1] at e
    rwa [← show picture Z S (A x) (b x) = (P x).picture (Z.board S) from e]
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
    exact leave ⟨⟨d.front_boundary (cir x) h.1.1 h.1.2,inside⟩,prep.internal h.2 (ok x h.1)⟩
  · intro x h
    exact ((A x).prepared Z S hD (p x) h.1.2 h.2).logic (ok x h.1) (fun _ => rfl) (fun _ => rfl)
  · change d.working (b s) ∧ (P s).Closed r D
    refine ⟨⟨by rw [hs]; exact init.1,show ClosedBox (p s) from origin.symm ▸ base⟩,?_⟩
    unfold P
    rw [origin]
    exact ha
  · change Completes (bits (p s)) _
    rw [origin]
    exact home_done I

theorem trapped (hD : RoomFor I D)
    (hc : Continuous b) (cir : ∀ x, (rig Z S).circle (b x))
    (hsn : ∀ j < 2*groups I, Continuous fun x => (A x).sn j)
    (hcs : ∀ j < 2*groups I, Continuous fun x => (A x).cs j)
    (safe : ∀ x, (picture Z S (A x) (b x)).Safe)
    {s : U} (hs : b s = (rig Z S).angles (home I)) (ha : A s = rest I)
    (no : ¬ I.canReverse) (t : U) :
    (rig Z S).inner (b t) ∧ ((A t).pose Z S ((rig Z S).decodeA (b t))).Open r D := by
  apply trapped_from Z S A b hD hc cir hsn hcs safe hs _ no t
  rw [ha]
  exact rest_closed Z S _

theorem full_circle (hD : RoomFor I D)
    (hc : Continuous b) (cir : ∀ x, (rig Z S).circle (b x))
    (hsn : ∀ j < 2*groups I, Continuous fun x => (A x).sn j)
    (hcs : ∀ j < 2*groups I, Continuous fun x => (A x).cs j)
    (safe : ∀ x, (picture Z S (A x) (b x)).Safe)
    {s t : U} (hs : b s = (rig Z S).angles (home I)) (ha : A s = rest I)
    (flat : ∀ y z, SaddleKin.Q (1/r^3) (r^10) ((rig Z S).rotL (b t) Z.D.leftHub y z) = 0) :
    I.canReverse := by
  by_contra no
  have h := trapped Z S A b hD hc cir hsn hcs safe hs ha no t
  exact ((rig Z S).off_plane (cir t) h.1 Z.D.leftHub).ne' (flat 0 0)

#print axioms trapped
#print axioms full_circle
end Front
end FreeNet.Distributed.Twelve
