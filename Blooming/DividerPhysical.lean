import DividerFlight
noncomputable section
namespace FreeNet.Distributed.Twelve.Hinge
open SaddleKin SaddleMount SaddleMount.DividerPose DividerTree DividerSpine
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ}
  (Z : Scheme I) (S : Scale I r D)

theorem landing_out (b : Spins I) (c : (Front.rig Z S).circle b)
    (ending : b (.inl Z.D.leftHub) = Front.spin Z S (Front.finish Z S) (.inl Z.D.leftHub))
    (h : (Front.rig Z S).inner b) : False := by
  have off := ((Front.rig Z S).off_plane c h Z.D.leftHub).ne'
  apply off
  unfold FreeNet.Layout.rotL
  rw [ending]
  exact Front.landing Z S Z.D.leftHub 0 0

namespace Flight
variable {U : Type} [TopologicalSpace U] [PreconnectedSpace U] {Z S}
  (F : Flight Z S U) {a : Angles I} {u : U} (h : F.starts a u)
include h

theorem support (t : U) (p : Support (groups I)) (x : V) :
    (F.base p).f t (coords x) = F.root.f t (coords (mounted Z S (F.angles h t) p x)) := by
  suffices ∀ m : ℕ, ∀ p : Support (groups I), supportDepth p ≤ m → ∀ x : V,
      (F.base p).f t (coords x) = F.root.f t (coords (mounted Z S (F.angles h t) p x)) from
    this _ p le_rfl x
  intro m
  induction m with
  | zero =>
    rintro (_|⟨s,i⟩) e y
    · rfl
    simp [supportDepth] at e
  | succ m ih =>
    rintro (_|⟨s,i⟩) e y
    · rfl
    have d : supportDepth (before s i) ≤ m := by
      change i.val+1 ≤ m+1 at e
      unfold before
      split
      · exact Nat.zero_le _
      simp only [supportDepth]; omega
    have f := (F.joint_fits h t s i).2 (coords y)
    rw [← F.angles_link h t s i] at f
    rw [f,assemble,← ih _ d]
    rfl

theorem blade (t : U) (i : Blade I) (x : SaddlePolygon.Point) :
    (F.leaf i).f t (coords (material Z S i x)) =
    F.root.f t (Front.orbit Z S (F.angles h t) (F.tipRead t) i x) := by
  rw [(F.blade_fits h t i).2,tip,← F.support h]
  rfl

theorem safe (ok : F.apart) (t : U) :
    (Front.picture Z S (F.angles h t) (F.tipRead t)).Safe := by
  intro i j ne x hx y hy eq
  apply ok t i j ne x hx y hy
  rw [F.blade h,F.blade h]
  exact congrArg (F.root.f t) eq

theorem necessary (hD : RoomFor I D) (inside : (a.pose Z S (home I)).Closed r D)
    (ok : F.apart) {t : U} (finish : F.landed t) : I.canReverse := by
  by_contra no
  have c (z) : (Front.rig Z S).circle (F.tipRead z) := fun i => (F.blade_fits h z i).1
  have q := Front.trapped_from Z S (F.angles h) F.tipRead hD F.continuous c
    (fun j p => (F.continuous_angles h j p).1) (fun j p => (F.continuous_angles h j p).2)
    (F.safe h ok) (F.origin h) (by rw [F.angles_start h]; exact inside) no t
  have ending : F.tipRead t (.inl Z.D.leftHub) =
      Front.spin Z S (Front.finish Z S) (.inl Z.D.leftHub) :=
    (initial (spindle Z S (.inl Z.D.leftHub))
      (F.base (Z.D.mount (.inl Z.D.leftHub))) (F.leaf (.inl Z.D.leftHub))
      (s:=t) (p:=Front.spin Z S (Front.finish Z S) (.inl Z.D.leftHub))
      (Front.spin_valid Z S (Front.finish Z S) (.inl Z.D.leftHub)) finish).1
  exact landing_out Z S (F.tipRead t) (c t) ending q.1

#print axioms support
#print axioms necessary
end Flight
end FreeNet.Distributed.Twelve.Hinge
