import DividerSpineJourney
import DividerMotionActual

noncomputable section
namespace FreeNet.Distributed.Twelve.Scheme
open DividerTree DividerTree.Slabs
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512

theorem ordered_iff {q : ℕ} (p t : Support q) :
    DividerSpine.Neighbor p t ↔ Slabs.order p t := by
  constructor
  · rintro ⟨s,i,rfl,rfl⟩
    unfold DividerSpine.before
    split <;> cases s <;> simp only [Slabs.order,Slabs.next,Slabs.rank,supportDepth] <;> omega
  · intro h
    rcases t with _|⟨s,i⟩
    · exact (Nat.not_lt_zero _ h.2).elim
    refine ⟨s,i,?_,rfl⟩
    apply Slabs.rank_inj
    unfold DividerSpine.before
    rcases p with _|⟨_|_,k⟩ <;> cases s <;> split <;>
      simp only [Slabs.order,Slabs.next,Slabs.rank,supportDepth] at * <;> omega

variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ}
    {Z : Scheme I} {S : Scale I r D}
namespace Joints
variable (A : Z.Joints S)

theorem routing : Slabs.Routing Z.D.mount A.build := by
  refine ⟨rfl,?_⟩
  intro i j
  change Z.link i j ↔ _
  rcases i with p|b <;> rcases j with t|c
  · exact ordered_iff p t
  · exact eq_comm
  · rfl
  · rfl

#print axioms routing
end Joints
end FreeNet.Distributed.Twelve.Scheme
