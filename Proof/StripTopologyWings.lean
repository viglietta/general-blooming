import StripTopologyTrack
noncomputable section
namespace PairedInteger.Strip.Topology.Track
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.Strip.Source (explicit_scale)
open DividerSpine SaddlePolygon SaddlePolygon.Boundary
open scoped Classical
set_option maxHeartbeats 320000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {m : ℕ} {I : SingleCut.Instance m} {r D : ℝ}
   (Z : Scheme I) (S : Scale I r D)

theorem leftRun (i : Fin (groups I)) :
    WingRun (Z.baseSheet S (some (false,i))).outline S.leftChain false
      ((Z.rowCuts S).mark i+1) ((Z.rowCuts S).stopAt (i.val+1)) :=
  Z.leftSection S (p:=some (false,i)) _ rfl ((Z.rowCuts S).stopAt_after i)
    (fun _ h u => (Z.rowCuts S).span_succ i h u)

theorem leftEnd (i : Fin (groups I)) :
    ArmEnd (Z.baseSheet S (before false i)).outline S.leftChain false ((Z.rowCuts S).mark i) := by
  rw [←(Z.rowCuts S).stopAt_first i]
  have hi : (Z.rowCuts S).stopAt i.val < S.leftChain.n := by
    rw [(Z.rowCuts S).stopAt_first]; exact (Z.rowCuts S).within i
  rcases i with ⟨_|k,h⟩
  · have t := Z.leftSection S (p:=none) (Z.baseSheet S none).outline rfl (Nat.zero_le _)
      (fun _ _ u => (Z.rowCuts S).span_zero u)
    have p := Trail.step_vertices (P:=(Z.baseSheet S none).outline) (s:=false)
      (a:=Chain.bridgeTip false) (b:=Chain.bridgeTip true) (Z.spare_corners S)
    exact first t p.1 hi
  let l : Fin (groups I) := ⟨k,by omega⟩
  have v := (left_seam (Z.rowCuts S) (Z.colCuts S) l (Z.baseSheet S (before false l)).outline
    (Z.baseSheet S (some (false,l))).outline).2
  exact later (leftRun Z S l) v hi

theorem rightRun (i : Fin (groups I)) :
    WingRun (Z.baseSheet S (some (true,i))).outline S.rightChain true
      ((Z.colCuts S).mark i+1) ((Z.colCuts S).stopAt (i.val+1)) :=
  Z.rightSection S (p:=some (true,i)) _ rfl ((Z.colCuts S).stopAt_after i)
    (fun _ h u => (Z.colCuts S).span_succ i h u)

theorem rightEnd (i : Fin (groups I)) :
    ArmEnd (Z.baseSheet S (before true i)).outline S.rightChain true ((Z.colCuts S).mark i) := by
  rw [←(Z.colCuts S).stopAt_first i]
  have hi : (Z.colCuts S).stopAt i.val < S.rightChain.n := by
    rw [(Z.colCuts S).stopAt_first]; exact (Z.colCuts S).within i
  rcases i with ⟨_|k,h⟩
  · have t := Z.rightSection S (p:=none) (Z.baseSheet S none).outline rfl (Nat.zero_le _)
      (fun _ _ u => (Z.colCuts S).span_zero u)
    have p := Trail.step_vertices (P:=(Z.baseSheet S none).outline) (s:=false)
      (a:=Chain.bridgeTip false) (b:=Chain.bridgeTip true) (Z.spare_corners S)
    exact first t p.2 hi
  let l : Fin (groups I) := ⟨k,by omega⟩
  have v := (right_seam (Z.rowCuts S) (Z.colCuts S) S.width_eq l (Z.baseSheet S (before true l)).outline
    (Z.baseSheet S (some (true,l))).outline).2
  exact later (rightRun Z S l) v hi

theorem outgoing (d : Bool) (i : Fin (groups I)) :
    let P := (Z.baseSheet S (before d i)).outline
    let Q := (Z.baseSheet S (some (d,i))).outline
    Through P Q false (Paired.Hinge.sourcePt Z S d i) ∧
    Through Q P false (Paired.Hinge.targetPt Z S d i) := by
  dsimp only
  cases d <;> simp only [Paired.Hinge.sourcePt,Paired.Hinge.targetPt,Bool.false_eq_true,ite_false,ite_true]
  · exact around (s:=false) (a:=(Z.rowCuts S).mark i) (b:=(Z.rowCuts S).stopAt (i.val+1))
      (P:=(Z.baseSheet S (before false i)).outline) (Q:=(Z.baseSheet S (some (false,i))).outline)
      (Z.rowCuts S) ((Z.rowCuts S).within i) (leftEnd Z S i)
      (leftRun Z S i) (left_seam (Z.rowCuts S) (Z.colCuts S) i
        (Z.baseSheet S (before false i)).outline (Z.baseSheet S (some (false,i))).outline).2
  have e := around (s:=true) (a:=(Z.colCuts S).mark i) (b:=(Z.colCuts S).stopAt (i.val+1))
    (P:=(Z.baseSheet S (before true i)).outline) (Q:=(Z.baseSheet S (some (true,i))).outline)
    (Z.colCuts S) ((Z.colCuts S).within i) (rightEnd Z S i)
    (rightRun Z S i) (right_seam (Z.rowCuts S) (Z.colCuts S) S.width_eq i
      (Z.baseSheet S (before true i)).outline (Z.baseSheet S (some (true,i))).outline).2
  exact ⟨reversed e.2,reversed e.1⟩

#print axioms outgoing
end PairedInteger.Strip.Topology.Track
end
