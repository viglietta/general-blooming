import SolverTriangularSerialWingRestricted
import SolverTriangularSerialWingTop
import SolverTriangularSerialWingOrderReads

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

variable {k : ℕ} (K : SingleCut.Instance k)

def rowKey (i : A K) : rowPlace K i ↪ Fin (Fintype.card (B K)) where
  toFun j := orderR K j.val
  inj' _ _ e := Subtype.ext ((orderR K).injective e)

def colKey (j : B K) : colPlace K j ↪ Fin (Fintype.card (A K)) where
  toFun i := orderL K i.val
  inj' _ _ e := Subtype.ext ((orderL K).injective e)

def rowIndex (i : A K) := compress (rowKey K i)
def colIndex (j : B K) := compress (colKey K j)

theorem rowIndex_lt (i : A K) {u v : rowPlace K i} :
    rowIndex K i u < rowIndex K i v ↔ orderR K u.val < orderR K v.val :=
  compress_lt (rowKey K i)

theorem colIndex_lt (j : B K) {u v : colPlace K j} :
    colIndex K j u < colIndex K j v ↔ orderL K u.val < orderL K v.val :=
  compress_lt (colKey K j)

theorem rowKey_read (h : Computes s (fun x => NCLWord.encode (I x)))
    (i : ∀ x, A (I x)) :
    Count (Computes.extend s (labels (fun x => rowPlace (I x) (i x))))
      (fun y => (rowKey (I y.1) (i y.1) y.2).val) := by
  let t := labels (fun x => rowPlace (I x) (i x))
  exact orderR_read (h.weaken t) (i:=fun y => y.2.val) (Computes.inner s t)

theorem colKey_read (h : Computes s (fun x => NCLWord.encode (I x)))
    (j : ∀ x, B (I x)) :
    Count (Computes.extend s (labels (fun x => colPlace (I x) (j x))))
      (fun y => (colKey (I y.1) (j y.1) y.2).val) := by
  let t := labels (fun x => colPlace (I x) (j x))
  exact orderL_read (h.weaken t) (i:=fun y => y.2.val) (Computes.inner s t)

#print axioms colKey_read
#print axioms rowKey_read

end TriangleTree.Comparisons.Wing
