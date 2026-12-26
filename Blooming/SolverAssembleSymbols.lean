import SolverAssemblePlate

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity ConvexUnfolding SaddleShell SaddleShell.DividerMotion
open FiniteDrawing.Compile.Serial (Computes)
open SectionF.RegisteredListFold (encodeList)
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512
namespace Enumeration

open Bridge.Emit (ones)
def token (i : ℕ) (a b c : Bool) : Word :=
  pairWords (ones i) (pairWords [a] (pairWords [b] [c]))

variable {μ t : ℝ} {A : Plate μ t} {n : ℕ} (e : Fin n ≃ A.Edge)
def keyWord {l : A.Face} (j : Key l) :=
  token (e.symm j.edge).val j.along j.high j.swinging

def faceWord (l : A.Face) := encodeList ((keys e l).map (keyWord e))

def base (n : ℕ) (b : Bool) :=
  encodeList ((List.finRange n).map fun i => token i.val false b false)

def strip (i : ℕ) (b : Bool) :=
  encodeList [token i false false b,token i false true b,token i true false b,token i true true b]

theorem base_front : faceWord e .front = base n false := by
  simp only [faceWord,keys,List.map_map,base,Function.comp_def,keyWord,Key.edge,
    Key.along,Key.high,Key.swinging,Equiv.symm_apply_apply]

theorem base_back : faceWord e .back = base n true := by
  simp only [faceWord,keys,List.map_map,base,Function.comp_def,keyWord,Key.edge,
    Key.along,Key.high,Key.swinging,Equiv.symm_apply_apply]

theorem strip_row (i : Fin n) (p : 0 < (A.K (e i)).shift) :
    faceWord e (.strip (e i) p) = strip i.val (decide (A.fixed ≠ some (e i))) := by
  simp only [faceWord,keys,Key.enum,List.map_cons,List.map_nil,strip,keyWord,Key.edge,
    Key.along,Key.high,Key.swinging,Equiv.symm_apply_apply]

def strips (i : Fin n) : Word :=
  if 0 < (A.K (e i)).shift
  then pairWords (strip i.val (decide (A.fixed ≠ some (e i)))) []
  else []

theorem pack_strips (l : List (Fin n)) :
    l.flatMap (strips e) = encodeList ((l.filterMap (rim e)).map (faceWord e)) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons,ih]
    by_cases p : 0 < (A.K (e i)).shift
    · simp [rim,strips,p,strip_row,encodeList,pairWords,List.append_assoc]
    · simp [rim,strips,p]

#print axioms pack_strips
end Enumeration
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
