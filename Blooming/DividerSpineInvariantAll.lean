import DividerSpineInvariantGeometry
import DividerLower
import ShellCreaseBasis

noncomputable section
namespace FreeNet.Distributed.Twelve.Scheme
open SaddleShell SaddleShell.DividerMotion DividerTree.Slabs
open scoped Classical
set_option maxHeartbeats 390000
set_option synthInstance.maxSize 512
variable {n : ℕ} {I : SingleCut.Instance n} {r D μ η δ η' δ' σ : ℝ}
    {Z : Scheme I} {S : Scale I r D} {A B : Z.Joints S}

namespace Joints
theorem dock_unique (A : Z.Joints S) (a : A.build.Landing η) :
    a.frame = S.dock.basis := by
  apply Homeomorph.ext
  intro P
  obtain ⟨x,rfl⟩ := (A.build.panel A.build.hub).frame.onto P
  exact (a.root x).trans (A.hub x).symm

theorem common (s : A.At 0 σ (Front.dial r (home I)))
    (s' : B.At 0 σ (Front.dial r (home I))) : A.SameStart B := by
  intro i
  exact ((A.get i).zero.symm.trans (s i)).trans ((s' i).symm.trans (B.get i).zero)

theorem invariant (s : A.At 0 σ (Front.dial r (home I)))
    (s' : B.At 0 σ (Front.dial r (home I)))
    (g : A.build.Good μ η δ) (k : B.build.Good μ η' δ')
    (a : A.build.Landing η) (b : B.build.Landing η') :
    (A.routing.shell g a).snapshot = (B.routing.shell k b).snapshot :=
  (common s s').snapshot g k a b ((A.dock_unique a).trans (B.dock_unique b).symm)

end Joints

local instance : PreconnectedSpace Time :=
  isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc

namespace Launch
variable (L : Z.Launch S)

theorem fixed_iff (room : RoomFor I D) (sm : Hinge.small r L.σ)
    (bound : L.σ ≤ Real.pi/3)
    (g : L.plain.build.Good μ L.η δ) (rule : Drawing.Rule) :
    (L.input g).data.Blooms rule ↔ I.canReverse := by
  obtain ⟨T⟩ := L.track
  let k := (Joints.common L.initial_at T.initial).good g
  rw [← T.on_input k g]
  constructor
  · rintro ⟨M,c⟩
    exact T.A.necessary k (T.shell k) room T.initial sm M
      ((T.shell k).weakest k.physical (T.folded k bound) (T.flat k bound) M c)
  · intro yes
    exact (T.shell k).all_rules k.physical (T.folded k bound) (T.flat k bound)
      (T.bloom k yes) rule

theorem one_scale (hd : 0 < δ) :
    ∃ μ, ∃ g : L.plain.build.Good μ L.η δ,
    ∀ A : Z.Joints S, A.At 0 L.σ (Front.dial r (home I)) →
      ∃ k : A.build.Good μ L.η δ, ∀ a : A.build.Landing L.η,
        (A.routing.shell k a).snapshot = L.input g := by
  obtain ⟨μ,g⟩ := L.plain.build.scale L.pos hd
  refine ⟨μ,g,?_⟩
  intro A s
  let k := (Joints.common L.initial_at s).good g
  exact ⟨k,fun a => Joints.invariant s L.initial_at k g a L.fixedEnd⟩

#print axioms fixed_iff
#print axioms one_scale
end Launch
end FreeNet.Distributed.Twelve.Scheme
