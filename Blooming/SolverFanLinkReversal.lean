import SolverFanLinkRows
import SolverFanLinkColumns
import SolverFanPlanBook
import SolverBookHubPlan
import SolverFanJointHub

noncomputable section
namespace TriangleTree.Crossing.Strip
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing Book.Attach
open Blade.Joint (Entry universal)
open Blade.Joint.Plan (Run)
open FanSample (rowTurns colTurns rowChart colChart bound rowCount colCount)
open FanSample.Clip (Interval rowPanels colPanels)
open FanSample.Deck (base vertices)
open Book.Clear (Driven rowTrim colTrim rowClipped colClipped)
open scoped Classical
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 390000

variable {ι : Type} {f g : ι → Face} {k : ℕ} {I : SingleCut.Instance k} {r θ : ℝ}
    {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}
    {E G : Entry f} {a : Fans.Layout I ι} {b : BoardSize I r (bound I)}

variable {α : Type} {D : FiniteDrawing.Data α} {j : ι → α}
    {rule : SaddleShell.ContactPolicy} {l h t : ℝ}

theorem hub_flat (p : l < h)
    (left : G.model = coverL I S T l h) (right : E.model = coverR I S T l h)
    (L : Driven S T θ (.inl none) g G) (R : Driven S T θ (.inr none) g E) :
    ∃ w, (g G.label).apex = (g E.label).atPoint w := by
  rw [L.stop,R.stop,left,right]
  exact Blade.Joint.at_half I S T p

theorem reversal (start : 0 < t) (small : t ≤ r^140) (p : l < h)
    (different : G.label ≠ E.label)
    (left : G.model = coverL I S T l h) (right : E.model = coverR I S T l h)
    (L : Driven S T (Book.Clear.first S T t) (.inl none) g G)
    (R : Driven S T (Book.Clear.first S T t) (.inr none) g E)
    (rows : RowPlan S T a b (Book.Clear.first S T t) g G)
    (cols : ColPlan S T a b (Book.Clear.first S T t) g E)
    (inj : Function.Injective a.addr)
    (corners : Blade.Joint.Corners D j f g)
    (inside : Blade.Joint.PrivateInteriors D j f)
    (motion : FiniteDrawing.Motion D rule) : I.canReverse := by
  let u : HubPlan I S T g E G l h :=
    Book.Clear.hubPlan start small p different left right L.start R.start L.stop R.stop
  obtain ⟨w,⟨H⟩⟩ := ShadowRig.of_runs (a := a) (b := b) (p := home I)
    (P := universal f g r) u rows.page.read cols.page.read inj rows.run cols.run
  exact H.necessary corners inside (hub_flat p left right L R)
    (home_inside I).closed (home_done I) motion

#print axioms reversal
end TriangleTree.Crossing.Strip
