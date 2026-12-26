import SolverAssembleNumbered
import SolverAssembleCost

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity ConvexUnfolding SaddleShell SaddleShell.DividerMotion
open FiniteDrawing.Compile.Serial (Computes)
open SectionF.RegisteredListFold (encodeList)
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512
namespace Enumeration

variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    {B : ∀ x, Model (I x)}

abbrev byTile (s : Ω → Word) (I : ∀ x, SingleCut.Instance (n x)) :=
  Computes.extend s (Serial.labels (fun x => Tile (I x)))

def Each (s : Ω → Word) (N : ∀ x, Numbers (B x)) :=
  Inventory (byTile s I) (fun y => (B y.1).g.tree.plate y.2)
    (n:=fun y => (N y.1).n y.2) (fun y => (N y.1).e y.2)

theorem Each.write {N : ∀ x, Numbers (B x)} (h : Each s N)
    (src : Computes s (fun x => Bridge.NCLWord.encode (I x))) :
    Computes s (fun x => encodeList ((N x).all.map (N x).row)) := by
  let T := fun x => Tile (I x)
  let c := Serial.labels T
  let L := fun y : Sigma T => faces (A:=(B y.1).g.tree.plate y.2) ((N y.1).e y.2)
  let d := fun y : Sigma T => faceWord (A:=(B y.1).g.tree.plate y.2) ((N y.1).e y.2)
  have cost : Computes (byTile s I) (fun y => encodeList ((L y).map (d y))) := Inventory.rows h
  have u := encodeMap (c:=d) (l:=L)
    (fun y a => (N y.1).row ⟨y.2,a⟩) cost
    (((Computes.inner s c).weaken d).pair (Computes.inner _ _))
  apply (Computes.many (c:=c) (l:=fun x => Serial.list (T x))
    (fun x i => encodeList ((L ⟨x,i⟩).map fun a => (N x).row ⟨i,a⟩))
    (Serial.tiles src).words u).change
  intro x
  exact (N x).grouped _

#print axioms Each.write
end Enumeration
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
