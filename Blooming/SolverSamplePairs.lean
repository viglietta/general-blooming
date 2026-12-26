import SolverSampleCharts
import SolverTriangularSerialWingTerminal

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge
open FiniteDrawing.Compile.Serial (Computes)
open Comparisons Comparisons.Wing Book.Attach

def pairSlot {m u : ℕ} (len : m+1 = 2*u) (k : Fin u) : Fin m :=
  ⟨2*k.val,by omega⟩

theorem pairLast {m u : ℕ} (len : m+1 = 2*u) {k : Fin u} (h : k.val = u-1) :
    (pairSlot len k).succ = Fin.last m := by
  apply Fin.ext
  change 2*k.val+1 = m
  omega

theorem pairSample {m u : ℕ} (C : Chart m) (len : m+1 = 2*u)
    (f : FanSample.Index u → V) (e : ∀ x, C.sample x = f (Fin.cast len x)) (k : Fin u) :
    C.chain.face (pairSlot len k).succ =
      ⟨coords C.apex,coords (f (FanSample.low k)),coords (f (high k))⟩ := by
  rw [C.chain.pair]
  change Face.mk (coords C.apex) (coords (C.sample (pairSlot len k).castSucc))
    (coords (C.sample (pairSlot len k).succ)) = _
  exact congrArg₂ (Face.mk (coords C.apex)) (congrArg coords (e _)) (congrArg coords (e _))

variable {k : ℕ} {K : SingleCut.Instance k} {r d : ℝ}
    (S : Space r (Fintype.card (A K))) (T : Space r (Fintype.card (B K))) (z : |d| ≤ 3)
    (i : A K) (j : B K)

def rowSlot (h : occupied K (plan K) i j) : Fin (rowTurns i) :=
  pairSlot (rowLen i) (rowIndex K i ⟨j,h⟩)

def colSlot (h : occupied K (plan K) i j) : Fin (colTurns j) :=
  pairSlot (colLen j) (colIndex K j ⟨i,h⟩)

theorem rowFace (h : occupied K (plan K) i j) :
    (rowChart S T z i).chain.face (rowSlot i j h).succ =
      ⟨coords (rowChart S T z i).apex,coords (rowPoint S d i j false),
        coords (rowPoint S d i j true)⟩ := by
  have p := rowEndpoints S d i j h
  rw [rowSlot,pairSample _ (rowLen i) _ (rowSample S T z i),p.1,p.2]

theorem colFace (h : occupied K (plan K) i j) :
    (colChart S T z j).chain.face (colSlot i j h).succ =
      ⟨coords (colChart S T z j).apex,coords (colPoint T d i j false),
        coords (colPoint T d i j true)⟩ := by
  have p := colEndpoints T d i j h
  rw [colSlot,pairSample _ (colLen j) _ (colSample S T z j),p.1,p.2]

theorem rowLast :
    (rowSlot i (rowEnd K i).val (rowEnd K i).property).succ = Fin.last (rowTurns i) :=
  pairLast (rowLen i) (k:=rowIndex K i (rowEnd K i)) (rowEnd_index K i)

theorem colLast :
    (colSlot (colEnd K j).val j (colEnd K j).property).succ = Fin.last (colTurns j) :=
  pairLast (colLen j) (k:=colIndex K j (colEnd K j)) (colEnd_index K j)

#print axioms rowFace
#print axioms colFace
#print axioms rowLast
#print axioms colLast

end TriangleTree.FanSample
