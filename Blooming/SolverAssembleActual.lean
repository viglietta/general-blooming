import SolverAssembleNumbered
import SolverPairedRaw
import SolverShellShiftRawHead

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity ConvexUnfolding SaddleShell SaddleShell.DividerMotion
open FiniteDrawing.Compile.Serial (Computes)
open SectionF.RegisteredListFold (encodeList)
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512
namespace Enumeration

variable {k : ℕ} {I : SingleCut.Instance k} (B : Model I)

abbrev sheetAt (i : Tile I) := B.Z.sheet B.S (Front.finish B.Z B.S) i
abbrev headAt (i : Tile I) := B.Z.rawHead B.S (Front.finish B.Z B.S) i

def actual : Numbers B where
  n i := (sheetAt B i).outline.n (headAt B i) + 1
  e i := Paired.index (sheetAt B i) (headAt B i)

theorem actual_count (i : Tile I) : (actual B).n i ≤ 12 := by
  have h := Fintype.card_congr ((actual B).e i)
  simp only [Plate.Edge,Fintype.card_fin] at h
  exact h.trans_le (B.counted i)

theorem actual_keys (a : Label B) : ((actual B).entries a).length ≤ 12 := by
  rcases a with ⟨i,l⟩
  cases l with
  | front | back =>
    simpa only [Numbers.entries,keys,List.length_map,List.length_finRange] using actual_count B i
  | strip _ _ => simp [Numbers.entries,keys,Key.enum]

#print axioms actual_count
#print axioms actual_keys
end Enumeration
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
