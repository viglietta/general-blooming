import SolverShellShiftWingInstance
import SolverShellShiftHubLoop
import SolverShellShiftRawHead

noncomputable section
namespace FreeNet.Distributed.Twelve.Scheme
open DividerSpine SaddlePolygon
open DividerTree (Support)
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ} (Z : Scheme I) (S : Scale I r D)

def supportStart : Support (groups I) → Point
  | none => Chain.bridgeTip false
  | some (false,i) => S.leftChain.entry false (Z.rowMark i)
  | some (true,i) => S.rightChain.entry true (Z.colMark i)

def supportRun : Support (groups I) → Trail
  | none => S.leftChain.central S.rightChain ((Z.rowCuts S).stopAt 0) ((Z.colCuts S).stopAt 0)
  | some (false,i) => S.leftChain.around false (Z.rowMark i) ((Z.rowCuts S).stopAt (i.val+1))
  | some (true,i) => S.rightChain.around true (Z.colMark i) ((Z.colCuts S).stopAt (i.val+1))

theorem supportLoop (p : Support (groups I)) :
    Trail.Loop (Z.baseSheet S p).outline (Z.supportStart S p) (Z.supportRun S p) := by
  rcases p with _|⟨(_|_),i⟩
  · let P := (Z.baseSheet S none).outline
    have l := Z.leftSection S (p:=none) P rfl (Nat.zero_le _) (fun _ _ h => (Z.rowCuts S).span_zero h)
    have g := Z.rightSection S (p:=none) P rfl (Nat.zero_le _) (fun _ _ h => (Z.colCuts S).span_zero h)
    exact center_loop (Z.rowCuts S) (Z.colCuts S) S.width_eq
      (K:=Z.support S none) (P:=P) (fun _ h => h.1.2.2.1) (Z.spare_corners S) l g
  · let P := (Z.baseSheet S (some (false,i))).outline
    let A := Z.rowCuts S
    have t := Z.leftSection S (p:=some (false,i)) (a:=A.mark i + 1) P rfl
      (A.stopAt_after i) (fun _ h u => A.span_succ i h u)
    exact t.loop A (left_seam A (Z.colCuts S) i
      (Z.baseSheet S (DividerSpine.before false i)).outline P).2
  let P := (Z.baseSheet S (some (true,i))).outline
  let B := Z.colCuts S
  have t := Z.rightSection S (p:=some (true,i)) (a:=B.mark i + 1) P rfl
    (B.stopAt_after i) (fun _ h u => B.span_succ i h u)
  exact t.loop B (right_seam (Z.rowCuts S) B S.width_eq i
    (Z.baseSheet S (DividerSpine.before true i)).outline P).2

theorem supportHead_eq (p : Support (groups I)) :
    Z.supportHead S p = (Z.supportLoop S p).start := by
  apply Subtype.ext
  change (Z.supportHead S p).val = Z.supportStart S p
  rcases p with _|⟨(_|_),i⟩
  · exact (Z.spare_corners S).choose_spec.1
  · exact (left_seam (Z.rowCuts S) (Z.colCuts S) i
      (Z.baseSheet S (DividerSpine.before false i)).outline
      (Z.baseSheet S (some (false,i))).outline).2.choose_spec.2
  exact (right_seam (Z.rowCuts S) (Z.colCuts S) S.width_eq i
    (Z.baseSheet S (DividerSpine.before true i)).outline
    (Z.baseSheet S (some (true,i))).outline).2.choose_spec.1

#print axioms supportLoop
end FreeNet.Distributed.Twelve.Scheme
