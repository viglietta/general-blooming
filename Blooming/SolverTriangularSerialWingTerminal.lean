import SolverTriangularSerialWingOrderSpots
import SolverWingTable

noncomputable section
namespace TriangleTree.Comparisons.Wing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge.Emit
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512

open Pattern Bridge
open Serial (Listed Layout labels list code nodup total Reads Policy)
variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}

open TriangleTree.Crossing

variable {k : ℕ} (K : SingleCut.Instance k)
def rowEnd (i : A K) : rowPlace K i :=
  (rowIndex K i).symm ⟨Fintype.card (rowPlace K i) - 1, Nat.sub_lt (rowPlace_count K i).1
    (by decide)⟩

def colEnd (j : B K) : colPlace K j :=
  (colIndex K j).symm ⟨Fintype.card (colPlace K j) - 1, Nat.sub_lt (colPlace_count K j).1
    (by decide)⟩

theorem rowEnd_index (i : A K) :
    (rowIndex K i (rowEnd K i)).val = Fintype.card (rowPlace K i) - 1 :=
  congrArg Fin.val ((rowIndex K i).apply_symm_apply _)

theorem colEnd_index (j : B K) :
    (colIndex K j (colEnd K j)).val = Fintype.card (colPlace K j) - 1 :=
  congrArg Fin.val ((colIndex K j).apply_symm_apply _)

theorem rowEnd_max (i : A K) (j : B K) (a : occupied K (plan K) i j) :
    orderR K j ≤ orderR K (rowEnd K i).val := by
  by_contra! b
  have h := (rowIndex_lt K i (u:=rowEnd K i) (v:=⟨j,a⟩)).mpr b
  rw [Fin.lt_def,rowEnd_index] at h
  have e := (rowIndex K i ⟨j,a⟩).isLt
  omega

theorem colEnd_max (j : B K) (i : A K) (a : occupied K (plan K) i j) :
    orderL K i ≤ orderL K (colEnd K j).val := by
  by_contra! b
  have h := (colIndex_lt K j (u:=colEnd K j) (v:=⟨i,a⟩)).mpr b
  rw [Fin.lt_def,colEnd_index] at h
  have e := (colIndex K j ⟨i,a⟩).isLt
  omega

theorem rowEnd_good (i : A K) {d : ℝ} (a : d ≤ 3) :
    Profile.good (Profile.station d i (rowEnd K i).val) :=
  Profile.terminal_site (plan K) (free_plan K) a
    (last_row (rowEnd K i).property (rowEnd_max K i))

theorem colEnd_good (j : B K) {d : ℝ} (a : d ≤ 3) :
    Profile.good (Profile.station d (colEnd K j).val j) :=
  Profile.terminal_site (plan K) (free_plan K) a
    (last_col (colEnd K j).property (colEnd_max K j))

#print axioms rowEnd_good
#print axioms colEnd_good

end TriangleTree.Comparisons.Wing
