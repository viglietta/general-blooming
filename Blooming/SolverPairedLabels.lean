import SolverPairedAddresses
import SolverPairedCommon

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity ConvexUnfolding
open FiniteDrawing.Compile.Serial (Computes)
open SectionF.RegisteredListFold (encodeList)
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

abbrev Faces (Z : Layout) (i : SourceInput) := Label (model Z i)
abbrev Keys (Z : Layout) (y : Sigma (Faces Z)) := Address (model Z y.1) y.2
abbrev Samples (Z : Layout) := Sigma (Keys Z)

def initial {Z : Layout} (z : Samples Z) :=
  SaddleKin.point (start (model Z z.1.1) z.1.2 z.2)
def finalPos {Z : Layout} (z : Samples Z) :=
  SaddleKin.point (stop (model Z z.1.1) z.1.2 z.2)

theorem Build.of_labels {Z : Layout} {s : SourceInput → Word}
    (input : Computes source s)
    (c : ∀ i, Faces Z i → Word) (l : ∀ i, List (Faces Z i))
    (d : ∀ y, Keys Z y → Word)
    (perm : ∀ i, Function.Bijective (l i).get)
    (labels : Computes s (fun i => encodeList ((l i).map (c i))))
    (corners : Computes (Computes.extend s c) (fun y => encodeList
      ((Key.enum y.2.2).map (d y))))
    (p : VectorData (Computes.extend (Computes.extend s c) d) initial)
    (q : VectorData (Computes.extend (Computes.extend s c) d) finalPos) : Build := by
  let W : Writer s := ⟨Faces Z,c,l,Keys Z,d,fun y => Key.enum y.2.2,
    fun y j => initial (Z:=Z) ⟨y,j⟩,fun y j => finalPos (Z:=Z) ⟨y,j⟩,
    labels,corners,p,q⟩
  refine ⟨Z,s,input,W,fun i => ?_⟩
  let e := (Equiv.ofBijective _ (perm i)).trans (model Z i).X.names
  exact W.from_corners (B:=model Z i) (x:=i) e
    (fun j => coordinates (model Z i) ((l i).get j))

#print axioms Build.of_labels
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
