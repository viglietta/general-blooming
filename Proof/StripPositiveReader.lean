import StripPositiveCosts

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.EffectivePlane (Plane)
open SaddleMount.Strip.Source (rootPlane tangentPlane carryPlanes)
open Complexity
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {X : Type} {s : X → Word} {n k j l : X → ℕ}
  {I : ∀ x, SingleCut.Instance (n x)}
  {b : ∀ x, Blade (I x)} {i : ∀ x, Tile (I x)}
  {t : ∀ x, DividerTree.Support (groups (I x))}

theorem Table.reader (a : Start s I) (u : Tally s j) (T : ∀ x, Table (I x) (j x) (l x)) :
    Reader s (fun x => (T x).coating) := by
  refine ⟨a,a.accuracy_time u,?_,?_⟩
  · let L := Serial.labels (fun x => Tile (I x))
    exact Read.folded_cost (s:=Computes.extend s L) (I:=fun y => I y.1)
      (i:=fun y => y.2) (a.weaken L) (u.weaken L) (Computes.inner s L)
  let B := Serial.labels (fun x => FreeSlot (I x))
  have h := Computes.inner s B
  have z := Read.wall_cost (s:=Computes.extend s B) (I:=fun y => I y.1)
    (i:=fun y => y.2.1) (k:=fun y => y.2.2.val.val)
    (a.weaken B) (u.weaken B) h.fst h.snd
  refine z.change ?_
  intro y
  exact congrArg planeCode (free_read (j y.1) y.2.2.property).symm

theorem Table.mesh_cost (a : Start s I) (u : Tally s j) (T : ∀ x, Table (I x) (j x) (l x)) :
    Computes s (fun x => ContinuousBlooming.Drawings.Integer.code (T x).coating.output) :=
  (Table.reader a u T).output

#print axioms Table.mesh_cost
end PairedInteger.Strip.Topology
