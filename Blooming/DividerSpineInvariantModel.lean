import DividerSpineInvariantAll
import DividerDecision

noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleShell SaddleShell.DividerMotion
open scoped Classical
set_option maxHeartbeats 240000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r D η σ : ℝ}
    {Z : Scheme I} {S : Scale I r D} {A B : Z.Joints S}

namespace Scheme.Joints.SameStart
def landing (h : A.SameStart B) (a : A.build.Landing η) :
    B.build.Landing η where
  frame := S.dock.basis
  rigid := S.dock.rigid
  root := B.hub
  far := by
    intro i ne P hp
    have p : P ∈ (A.build.panel i).front := by rw [h.panel]; exact hp
    have g := a.far i ne P p
    rw [A.dock_unique a] at g
    change (S.dock.basis (DividerMotion.run 0 false 1 (Z.list A.get i) P)).1 ≤ -η at g
    rw [h.final_run] at g
    exact g
end Scheme.Joints.SameStart

namespace Model
variable (B : Model I)
theorem ready (i : Tile I) :
    Initial (B.Z.angle B.S B.σ (Front.dial B.r (home I)) i) := by
  rw [← B.initial i,(B.A.get i).zero]
  exact (B.A.get i).initial

def linear := B.Z.linearJoints B.S B.σ B.ready
theorem same : B.A.SameStart B.linear := fun i =>
  (B.A.get i).zero.symm.trans (B.initial i)

def staticInput :=
  (B.linear.routing.shell (B.same.good B.g) (B.same.landing B.terminal)).snapshot

theorem canonical : B.X.snapshot = B.staticInput :=
  B.same.snapshot B.g (B.same.good B.g) B.terminal
    (B.same.landing B.terminal) (B.A.dock_unique B.terminal)

theorem canonical_iff (rule : Drawing.Rule) :
    B.data.Blooms rule ↔ B.staticInput.data.Blooms rule := by
  change B.X.data.Blooms rule ↔ _
  rw [B.X.blooms_static,B.canonical]

theorem static_exact (I : SingleCut.Instance n) (rule : Drawing.Rule) :
    (chosen I).staticInput.data.Blooms rule ↔ I.canReverse :=
  ((chosen I).canonical_iff rule).symm.trans ((chosen I).iff (chosen_exact I) rule)

#print axioms canonical
#print axioms static_exact
end Model
end FreeNet.Distributed.Twelve
