import SolverTriangularSerialWingOrder
import SolverWingConflict

noncomputable section
namespace TriangleTree.Comparisons.Wing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge.Emit
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512

open Pattern SaddleMount.AcyclicStress
variable {k : ℕ} (K : SingleCut.Instance k)

theorem room : 26 ≤ links K + 1 := by unfold links; omega

def arrange : Small (links K) ≃ A K :=
  (Local.assignment (room K) (conflict K)).trans (init K)

def plan : Design K := pattern (enough K) (arrange K) (target K)

theorem plan_thin : thin (plan K) := pattern_thin _ _ _

theorem small_conflict : Local.Sparse (conflict K) := by
  apply Local.sparse (enough K) (init K) (target K) (fun i j => ¬vacant K i j)
    (used (padded K) (selector K) (marked K))
    (GuardSlots.rightUsed (padded K) (selector K) (marked K))
  · intro i j h
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    cases eq : rect (padded K) (selector K) (Twelve.marked K) i j
    · exact (h eq).elim
    · rfl
  · intro i j h
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    cases eq : rect (padded K) (selector K) (Twelve.marked K) i j
    · exact (h eq).elim
    · rfl
  · exact used_card _ _ _
      (GuardPadding.occurrence (ForkTransfer.G K) _ _ (ForkTransfer.occurrence K))
  · exact GuardSlots.rightUsed_card _ _ _
      (GuardPadding.unary (ForkTransfer.G K) _ _ (ForkTransfer.unary K))

theorem edge_vacant (e : Edge (links K)) :
    vacant K ((plan K).l e) ((plan K).r e) := by
  by_contra h
  exact Local.legal (room K) (conflict K) (small_conflict K) (src (enough K) e) ⟨e,rfl,h⟩

theorem free_plan (i : A K) (j : B K) : guard K (plan K) i j → vacant K i j := by
  rintro ⟨e,rfl,rfl⟩
  exact edge_vacant K e

theorem margin : (plan K).margin =
    (Fintype.card (Edge (links K)) : ℝ)⁻¹ / (4 * ((4*links K+2 : ℕ) : ℝ)) := rfl

#print axioms free_plan
#print axioms margin

end TriangleTree.Comparisons.Wing
