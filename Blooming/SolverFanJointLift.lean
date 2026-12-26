import SolverFanJoint
import SolverFanFamily
import SolverFanMatch
import SolverBookPose

noncomputable section
namespace TriangleTree.Blade.Joint
open SaddleShell (Point Placement sqDist)
open Book.Attach (compose)
open Crossing (transport)

variable {U : Type} [TopologicalSpace U] {E F : U → Placement}

theorem placement_eq {P Q : Placement} (h : ∀ p, P.f p = Q.f p) : P = Q := by
  cases P with
  | mk f _ _ _ =>
    cases Q with
    | mk g _ _ _ =>
      have eq : f = g := funext h
      subst g
      rfl

def inverse (P : Placement) : Placement where
  f := source P
  cont := (homeo P).symm.continuous
  rigid := source_distance P
  affine p q t := by
    apply P.injective
    rw [source_spec,P.affine,source_spec,source_spec]

theorem ContinuousAtPoints.inverse_cont (c : ContinuousAtPoints E) :
    ContinuousAtPoints (fun x => inverse (E x)) :=
  fun _ => source_cont c continuous_const

theorem ContinuousAtPoints.evaluate {p : U → Point} (c : ContinuousAtPoints E)
    (h : Continuous p) : Continuous fun x => (E x).f (p x) := by
  have e (x : U) : source (inverse (E x)) (p x) = (E x).f (p x) := by
    apply (inverse (E x)).injective
    rw [source_spec]
    exact (source_cancel (E x) _).symm
  simpa only [e] using source_cont c.inverse_cont h

theorem ContinuousAtPoints.comp (c : ContinuousAtPoints E) (k : ContinuousAtPoints F) :
    ContinuousAtPoints (fun x => compose (E x) (F x)) :=
  fun p => c.evaluate (k p)

structure SameLengths (a b : Face) : Prop where
  hi : sqDist a.hi a.apex = sqDist b.hi b.apex
  base : sqDist a.hi a.lo = sqDist b.hi b.lo
  lo : sqDist a.lo a.apex = sqDist b.lo b.apex

theorem same_lengths {a b : Face} {P : Placement} (h : transport P b = a) :
    SameLengths a b := by
  subst a
  exact ⟨P.rigid _ _,P.rigid _ _,P.rigid _ _⟩

def oneFace (a : Face) (h : 0 < Book.Spine.size a) : Chain 0 where
  face _ := a
  fixed _ := rfl
  joined i := Fin.elim0 i
  proper _ := h

variable {g : U → Face} {s : U} {f : Face} {L : Placement}

theorem lift (m : Book.Spine.Moving g) (d : ∀ x, SameLengths (g x) f)
    (r : transport L f = g s) :
    ∃ A : U → Placement, ContinuousAtPoints A ∧ A s = L ∧
      ∀ x, transport (A x) f = g x := by
  let C (x : U) := oneFace (g x) (m.pos x)
  let P (x : U) := (C x).pose
  have moving : Moving P := ⟨m.apex,m.lo,fun _ => m.hi⟩
  have metric (x : U) : Isometric (P x) (P s) :=
    (C x).isometric (C s) (fun _ => (d x).hi.trans (d s).hi.symm)
      (fun _ => (d x).base.trans (d s).base.symm) ((d x).lo.trans (d s).lo.symm)
  let A (x : U) := compose ((P x).placement (P s)) L
  refine ⟨A,fun p => moving.static (P s) (L.f p),placement_eq (fun p => ?_),fun x => ?_⟩
  · exact carry_fixed (P := P s) (Q := P s) rfl rfl rfl (L.f p)
  · change transport ((P x).placement (P s)) (transport L f) = _
    rw [r]
    change Face.mk ((P x).carry (P s) (P s).apex)
      ((P x).carry (P s) (P s).pivot) ((P x).carry (P s) ((P s).sample 0)) = _
    rw [Pose.carry_apex,(metric x).pivot,(metric x).toRigid.head]
    rfl

#print axioms lift
end TriangleTree.Blade.Joint
