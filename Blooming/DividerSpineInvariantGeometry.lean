import DividerSpineInvariantPlate

noncomputable section
namespace FreeNet.Distributed.Twelve.Scheme
open SaddleShell SaddleShell.DividerMotion DividerTree.Slabs
open scoped Classical
set_option maxHeartbeats 110000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r D μ η δ η' δ' : ℝ}
    {Z : Scheme I} {S : Scale I r D} {A B : Z.Joints S}

namespace Joints.SameStart
theorem bridge_index (A : Z.Joints S) (g : A.build.Good μ η δ) (a : A.build.Landing η) :
    (A.routing.shell g a).snapshot.bridge.2.val.val = (Z.spare S).val := rfl

theorem frame_eq (A : Z.Joints S) (g : A.build.Good μ η δ) (a : A.build.Landing η) :
    (A.routing.shell g a).snapshot.frame = a.frame := rfl

theorem base_eq (A : Z.Joints S) (g : A.build.Good μ η δ) (a : A.build.Landing η) :
    (A.routing.shell g a).snapshot.plate = g.tree.plate := rfl

theorem last_eq (A : Z.Joints S) (g : A.build.Good μ η δ) (a : A.build.Landing η)
    (i : Tile I) (rear : Bool) (P : Point) :
    (A.routing.shell g a).snapshot.last i rear P =
      DividerMotion.run (depth μ) rear 1 (Z.list A.get i) P := rfl

variable (h : A.SameStart B)
include h

theorem snapshot (g : A.build.Good μ η δ) (k : B.build.Good μ η' δ')
    (a : A.build.Landing η) (b : B.build.Landing η')
    (f : a.frame = b.frame) :
    (A.routing.shell g a).snapshot = (B.routing.shell k b).snapshot := by
  refine Snapshot.eq _ _
    ((base_eq A g a).trans ((funext (h.plate g k)).trans (base_eq B k b).symm))
    ((bridge_index A g a).trans (bridge_index B k b).symm)
    ((frame_eq A g a).trans (f.trans (frame_eq B k b).symm)) ?_
  funext i rear P
  exact (last_eq A g a i rear P).trans ((h.final_run i (depth μ) rear P).trans
    (last_eq B k b i rear P).symm)

theorem same_input (g : A.build.Good μ η δ) (k : B.build.Good μ η' δ')
    (a : A.build.Landing η) (b : B.build.Landing η')
    (f : a.frame = b.frame) :
    Nonempty ((A.routing.shell g a).SameInput (B.routing.shell k b)) :=
  Actual.same_of_snapshot _ _ (h.snapshot g k a b f)

end Joints.SameStart
namespace Launch.Track
variable {L L' : Z.Launch S} (T : L.Track) (U : L'.Track)

theorem same_start (e : L.σ = L'.σ) : T.A.SameStart U.A := by
  intro i
  rw [T.start,U.start,e]

theorem same_geometry (e : L.σ = L'.σ)
    (g : T.A.build.Good μ L.η δ) (k : U.A.build.Good μ L'.η δ') :
    Nonempty ((T.shell g).SameInput (U.shell k)) :=
  (T.same_start U e).same_input g k T.landing U.landing rfl

theorem independent (T U : L.Track) (g : T.A.build.Good μ L.η δ) :
    ∃ k : U.A.build.Good μ L.η δ,
      Nonempty ((T.shell g).SameInput (U.shell k)) :=
  ⟨(T.same_start U rfl).good g,T.same_geometry U rfl g ((T.same_start U rfl).good g)⟩

theorem agrees : T.A.SameStart L.plain := fun i => T.start i

theorem fixed_snapshot (g : T.A.build.Good μ L.η δ)
    (k : L.plain.build.Good μ L.η δ') :
    (T.shell g).snapshot = L.input k :=
  T.agrees.snapshot g k T.landing L.fixedEnd rfl

theorem on_input (g : T.A.build.Good μ L.η δ)
    (k : L.plain.build.Good μ L.η δ') (rule : Drawing.Rule) :
    (T.shell g).data.Blooms rule ↔ (L.input k).data.Blooms rule := by
  rw [(T.shell g).blooms_static,T.fixed_snapshot g k]

#print axioms on_input
#print axioms same_geometry
#print axioms independent
end Launch.Track
end FreeNet.Distributed.Twelve.Scheme
