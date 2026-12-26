import SolverFanBallShaken
import SolverFanBallInitial
import SolverBookReaderPlane

noncomputable section
namespace TriangleTree.Book.Jacket.Grid
open SaddleShell
open SaddleKin (V coords)
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FanSample Attach Comparisons Comparisons.Wing
open FanSample.Clip (Interval)
open Clear.Order.Layout (corner upper)
open scoped Classical
set_option maxHeartbeats 255000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {k : ℕ} {r : ℝ}

open Growth Growth.Cover Casing Output
open TriangleTree.Blade.Joint (Corner)
open Deform (General Marks Gap mesh BoundsBall)
open Clear.Order.Layout (build realized)
open Crossing (BoardSize)
open CutBook (hubL hubR)
variable (I : SingleCut.Instance k) (S : Space r (Fintype.card (A I)))
    (T : Space r (Fintype.card (B I))) (b : BoardSize I r (bound I))
    {t μ d ε : ℝ} (pos : 0 < t) (small : t ≤ r^140)
    (f : (actual I S T b.modest pos small).model.Fits μ)
    (a : ((actual I S T b.modest pos small).model.wrap f).Closed)
    (serial : Site I → ℕ) (e : Function.Injective serial)
    (hd : 0 < d)
    (g : Gap (complex I) ((actual I S T b.modest pos small).model.wrap f).position d)
    (he : 0 < ε)

open Development
include a hd g he

theorem inverse {rule : ContactPolicy} (limit : ε ≤ r^100/2) :
    let p := ((actual I S T b.modest pos small).model.wrap f).position
    let q := (fixed I serial e).position p d ε
    ∀ {y : Skin I → Face} (u : Reader.Rows (Address.chart I) (q ∘ sew I) y),
      FiniteDrawing.Motion (Output.data y (Address.terminal u.linkage y)) rule → I.canReverse := by
  let X := actual I S T b.modest pos small
  let C := X.model.wrap f
  let M := fixed I serial e
  let q := M.position C.position d ε
  dsimp only
  intro y u
  obtain ⟨H,w1,w2,w3,w4⟩ := X.calibrated f a hd g
  let z := Address.terminal u.linkage y
  have b₁ : ∀ i c, Corner.get c (y i) = q (siteIDs I i c) := u.reads
  have b₂ : ∀ i j c l, cutIDs I i c = cutIDs I j l → c.get (z i) = l.get (z j) :=
    fun _ _ _ _ z => u.correspondence z
  let F := H.selected ((build I S T).stop S T b.modest) b₁ b₂
  obtain ⟨n,hb,positive,plane⟩ := u.planar
  have l (i : Tag I) (v : Corner) : Spine.ip n (v.get (H.copy z i)) = hb := by
    rw [H.get]
    exact plane _ _
  exact (built_mesh (M:=M) (rule:=rule) I S T b pos small hd he limit g (C.mesh_ball a)
    F w1 w2 w3 w4 positive l).2.2

#print axioms inverse
end TriangleTree.Book.Jacket.Grid
