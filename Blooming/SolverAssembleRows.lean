import SolverPairedLabels

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity ConvexUnfolding SaddleShell SaddleShell.DividerMotion
open FiniteDrawing.Compile.Serial (Computes)
open SectionF.RegisteredListFold (encodeList)
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

theorem all_pairs {n : ℕ} {I : SingleCut.Instance n} (B : Model I)
    (a : Label B) (m : List (Address B a)) (full : ∀ j, j ∈ m) :
    (m.map (fun j => (start B a j,stop B a j))).toFinset =
      B.corners (B.X.names a) := by
  rw [← coordinates B a]
  ext u
  simp only [List.mem_toFinset,List.mem_map,full,Key.listed,true_and]

theorem Build.by_rows {Z : Layout} {s : SourceInput → Word}
    (input : Computes source s)
    (c : ∀ i, Faces Z i → Word) (l : ∀ i, List (Faces Z i))
    (d : ∀ y, Keys Z y → Word) (m : ∀ y, List (Keys Z y))
    (full : ∀ y j, j ∈ m y)
    (perm : ∀ i, Function.Bijective (l i).get)
    (labels : Computes s (fun i => encodeList ((l i).map (c i))))
    (corners : Computes (Computes.extend s c) (fun y => encodeList
      ((m y).map (d y))))
    (p : VectorData (Computes.extend (Computes.extend s c) d) initial)
    (q : VectorData (Computes.extend (Computes.extend s c) d) finalPos) : Build := by
  let W : Writer s := ⟨Faces Z,c,l,Keys Z,d,m,
    fun y j => initial (Z:=Z) ⟨y,j⟩,fun y j => finalPos (Z:=Z) ⟨y,j⟩,
    labels,corners,p,q⟩
  refine ⟨Z,s,input,W,fun i => ?_⟩
  let e := (Equiv.ofBijective _ (perm i)).trans (model Z i).X.names
  exact W.from_corners (B:=model Z i) (x:=i) e
    (fun j => all_pairs (model Z i) ((l i).get j) _ (full ⟨i,(l i).get j⟩))

#print axioms Build.by_rows
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
