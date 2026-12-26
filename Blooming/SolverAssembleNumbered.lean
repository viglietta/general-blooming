import SolverAssembleSymbols
import SolverShellShiftTileCode

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity ConvexUnfolding SaddleShell SaddleShell.DividerMotion
open FiniteDrawing.Compile.Serial (Computes)
open SectionF.RegisteredListFold (encodeList)
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512
namespace Enumeration

variable {k : ℕ} {I : SingleCut.Instance k}

structure Numbers (B : Model I) where
  n : Tile I → ℕ
  e : ∀ i, Fin (n i) ≃ (B.g.tree.plate i).Edge

variable {B : Model I} (N : Numbers B)

namespace Numbers
def all := (Serial.list (Tile I)).sigma (fun i => faces (A:=B.g.tree.plate i) (N.e i))

def row (a : Label B) :=
  pairWords (Serial.code a.1) (faceWord (A:=B.g.tree.plate a.1) (N.e a.1) a.2)

def entries (a : Label B) : List (Address B a) := keys (N.e a.1) a.2

def word (a : Label B) (j : Address B a) := keyWord (N.e a.1) j

theorem get : Function.Bijective N.all.get := by
  refine ⟨List.nodup_iff_injective_get.mp ((Serial.nodup _).sigma fun i =>
    unique (A:=B.g.tree.plate i) (N.e i)),?_⟩
  rintro ⟨i,l⟩
  exact List.mem_iff_get.mp (List.mem_sigma.mpr ⟨Serial.total i,covered (N.e i) l⟩)

theorem cover (a : Label B) (j : Address B a) : j ∈ N.entries a :=
  allKeys (N.e a.1) j

open ConvexUnfolding.SectionI.Reg3 (encodeList_append)

theorem grouped (l : List (Tile I)) :
    (l.flatMap fun i => encodeList
      ((faces (A:=B.g.tree.plate i) (N.e i)).map fun a => N.row ⟨i,a⟩)) =
    encodeList ((l.sigma (fun i => faces (A:=B.g.tree.plate i) (N.e i))).map N.row) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons,List.sigma_cons,List.map_append,encodeList_append,List.map_map,ih]
    rfl

#print axioms get
#print axioms grouped
end Numbers
end Enumeration
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
