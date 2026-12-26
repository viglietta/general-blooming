import SolverRowBoundCertificate
import SolverAssembleContext

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity ConvexUnfolding SaddleShell SaddleShell.DividerMotion FiniteDrawing
open FiniteDrawing.Compile.Serial (Computes)
open SectionF.RegisteredListFold (encodeList)
open scoped Classical
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 512

namespace Enumeration.Numbers

variable {n : ℕ} {I : SingleCut.Instance n} {B : Model I} (N : Numbers B)

theorem edge_count (i : Tile I) : N.n i = (B.g.tree.plate i).n+1 := by
  have h := Fintype.card_congr (N.e i)
  simpa only [Plate.Edge,Fintype.card_fin] using h

theorem degree (a : Label B) :
    (N.entries a).length = (vertices (B.X.polygon (B.X.names a))).ncard := by
  rcases a with ⟨i,l⟩
  change _ = (vertices (B.X.polygon (B.X.name i l))).ncard
  rw [B.X.polygon_name]
  have h : (vertices l.polygon).ncard = B.g.degree i l := B.g.degree_eq i l
  rw [h]
  cases l with
  | front | back =>
    simp only [entries,keys,List.length_map,List.length_finRange]
    exact N.edge_count i
  | strip _ _ => rfl

theorem exact_pairs (a : Label B) : RowBound.Exact B (B.X.names a)
    ((N.entries a).map fun j => (start B a j,stop B a j)) :=
  ⟨all_pairs B a _ (N.cover a),by rw [List.length_map]; exact N.degree a⟩

#print axioms degree
#print axioms exact_pairs
end Enumeration.Numbers
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
