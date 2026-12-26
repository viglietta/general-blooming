import SolverFanBuiltAnchor
import SolverFanMeshRanks
import SolverFanBuiltShift

noncomputable section
namespace TriangleTree.Book.Output
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample Attach
open Clear (Key ambient first finish rowTrim colTrim)
open Clear.Order.Layout (Tile face spine decode)
open FanSample.Deck (Pt vertices)
open FanSample.Clip (Interval)
open Crossing (transport)
open scoped Classical
set_option maxHeartbeats 375000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096

open Clear.Order.Layout (build realized row_bounds col_bounds spine_bounds)
open TriangleTree.Blade.Joint (PrivateInteriors)
open Crossing (BoardSize)
variable {k : ℕ} {r t : ℝ} (I : SingleCut.Instance k)
    (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))
    (b : BoardSize I r (bound I)) {rule : SaddleShell.ContactPolicy}

open CutBook (hubL hubR)
open TriangleTree.Blade.Joint (Corner)
open TriangleTree.Deform (Marks Selected Gap General mesh BoundsBall)
variable {α β : Type} [Fintype α] {K : Set (Set α)} {p : α → SaddleShell.Point}
    {d ε : ℝ} {M : Marks α} {D : FiniteDrawing.Data β} {j : Tag I → β}
    {x y : Tag I → Face} {n : SaddleShell.Point} {w : ℝ}

theorem built_mesh (pos : 0 < t) (small : t ≤ r^140)
    (hd : 0 < d) (he : 0 < ε) (limit : ε ≤ r^100/2)
    (g : Gap K p d) (ball : BoundsBall (mesh K p))
    (F : Selected K p (M.position p d ε) ((build I S T).start S T b.modest t)
      ((build I S T).stop S T b.modest) x y D j)
    (ha : F.N (hubR I) .hi = M.a) (hb : F.N (hubR I) .lo = M.b)
    (hc : F.N (hubR I) .apex = M.c) (hh : F.N (hubL I) .apex = M.d)
    (positive : 0 < Spine.sq n) (plane : ∀ i (v : Corner), Spine.ip n (v.get (y i)) = w) :
    General (M.position p d ε) ∧ BoundsBall (mesh K (M.position p d ε)) ∧
      (FiniteDrawing.Motion D rule → I.canReverse) := by
  obtain ⟨fixed,l,u⟩ := built_anchor (M:=M) (I:=I) (S:=S) (T:=T) (z:=b.modest) pos small F ha hb hc hh
  obtain ⟨a,m,v,B,H,_⟩ := M.perturb fixed hd he g ball
  have q := F.private_mesh M H (half_pos hd) a
  exact ⟨a,B,fun motion => built_shift I S T b pos small
    (F.shift (r:=r) fun i => (v i).le.trans limit)
    (F.still m l) (F.still m u) positive plane q.1 q.2 motion⟩

#print axioms built_mesh
end TriangleTree.Book.Output
