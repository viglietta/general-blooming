import DividerReadyAux
noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleMount SaddleMount.GuardChord SaddlePolygon
open scoped Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r : ℝ}

open SaddleMount.DividerPose
namespace Angles
variable {D : ℝ} (a : Angles I) (Z : Scheme I) (S : Scale I r D) (hD : RoomFor I D)
  (p : Signals I)

include hD

theorem prepared (signals : ClosedBox p) (closed : (a.pose Z S p).Closed r D) :
    (a.pose Z S p).Prepared Z S := by
  constructor
  · intro l k
    have z : |readL p l| ≤ 4 ∧ |readR p k| ≤ 4 := pair_bounds (r:=p) (z:=4)
        signals.1 signals.2.1 signals.2.2 l k
    have m : DividerTree.phase (Z.D.mount (.inl l)) ≤ 2*groups I := phase_bound (Z.D.mount (.inl l))
    have u : DividerTree.phase (Z.D.mount (.inr k)) ≤ 2*groups I := phase_bound (Z.D.mount (.inr k))
    constructor <;> dsimp only [pose,Pose.scene]
    · exact ⟨S.left.toSmall,indexL Z S l,((Z.board S).row l).slope,z.1⟩
    · exact ⟨S.right.toSmall,indexR Z S k,((Z.board S).col k).slope,z.2⟩
    · exact a.leftChain Z S hD p closed l k (DividerTree.phase (Z.D.mount (.inl l))) m
    · exact a.rightChain Z S hD p closed l k (DividerTree.phase (Z.D.mount (.inr k))) u
    · exact cap m S
    · exact cap u S
  · intro i
    exact a.armsL Z S hD i
  · intro i
    exact a.armsR Z S hD i

#print axioms prepared
end Angles
end FreeNet.Distributed.Twelve
