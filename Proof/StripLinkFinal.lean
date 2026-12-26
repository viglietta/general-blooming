import StripLinkSurvey
import StripLinkBuffered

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

theorem high {p q : Point} (s : Pair.Small r) (h : gap p q ≤ r^51)
    (hq : 1 < Q (1/r^3) (r^10) (Frame.xyz q)) :
    1/2 < Q (1/r^3) (r^10) (Frame.xyz p) := by
  obtain ⟨x,y,z⟩ := to_error h
  have k := pow_pos s.pos 10
  have x' := Pair.abs_prod (abs_of_pos k).le x
  have y' := Pair.abs_prod (abs_of_pos k).le y
  rw [← pow_add,show (10:ℕ)+51=61 by rfl] at x' y'
  unfold Q at *
  linarith only [abs_le.mp x',abs_le.mp y',abs_le.mp z,hq,s.drop 61 0,s.drop 51 0]

variable [PreconnectedSpace U] {F : Redirect Z S a u} (G : F.Survey)
include G

theorem Survey.barrier (hD : RoomFor I D) (t : U)
    (box : let d := Front.rig Z S
           d.working (F.flight.tipRead t))
    (h : ((F.flight.angles F.start t).pose Z S
      ((Front.rig Z S).decodeA (F.flight.tipRead t))).Closed r D) :
    ((F.flight.angles F.start t).pose Z S
      ((Front.rig Z S).decodeA (F.flight.tipRead t))).Buffered (Z.board S) := by
  let p := (Front.rig Z S).decodeA (F.flight.tipRead t)
  let A := F.flight.angles F.start t
  let P := A.pose Z S p
  have prep := A.prepared Z S hD p box.2 h
  apply buffered prep.ready (fun b x => F.localPose t b (G.mark b x))
  · exact fun b => (G.affine b).after (F.local_rigid t b)
  · intro b x hx
    have e := Front.agree Z S A p
    have c : (Front.rig Z S).circle (F.flight.tipRead t) :=
      fun i => (F.flight.blade_fits F.start t i).1
    rw [show (Front.rig Z S).angles p = F.flight.tipRead t from
      (Front.rig Z S).chart_cancel c box.1] at e
    have v := congrArg (fun w => w.put b x) e
    change Front.orbit Z S A (F.flight.tipRead t) b x = P.put (Z.board S) b x at v
    exact v ▸ G.compare t b x hx
  · intro l k x hx y hy e
    exact G.clear t l k x hx y hy ((F.flight.root.f t).symm.injective e)

theorem Survey.necessary (hD : RoomFor I D)
    (start : (a.pose Z S (Twelve.home I)).Closed r D)
    (t : U)
    (endAt : let b := Sum.inl Z.D.leftHub
      Q (1/r^3) (r^10) (Frame.xyz (F.localPose t b (G.mark b (0,0)))) ≤ 1/2) :
    I.canReverse := by
  by_contra no
  have c (z) : (Front.rig Z S).circle (F.flight.tipRead z) :=
    fun i => (F.flight.blade_fits F.start z i).1
  have inside := Front.shadow_trapped Z S (F.flight.angles F.start) F.flight.tipRead hD
    F.flight.continuous c (fun j p => (F.flight.continuous_angles F.start j p).1)
    (fun j p => (F.flight.continuous_angles F.start j p).2) (G.barrier hD)
    (F.flight.origin F.start) (by rw [F.flight.angles_start F.start]; exact start) no t
  have e := G.compare t (.inl Z.D.leftHub) (0,0) (by
    simp only [Prod.norm_def,norm_zero,max_self]
    linarith only [GuardChord.reach_big S.left.toSmall])
  rw [Front.hub] at e
  have q := (Front.rig Z S).high_plane (c t) inside.1 Z.D.leftHub
  exact (not_lt.mpr endAt) (high S.left.toSmall e q)

#print axioms Survey.necessary
end Redirect
end FreeNet.Distributed.Twelve.Hinge
end
