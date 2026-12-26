import SolverFanShiftHub
import SolverFanShiftRows
import SolverFanShiftColumns
import SolverFanLinkReversal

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
    {rule : SaddleShell.ContactPolicy} {l h t : ℝ} {x y : ι → Face}

theorem perturbed (start : 0 < t) (small : t ≤ r^140) (p : l < h)
    (different : G.label ≠ E.label)
    (left : G.model = coverL I S T l h) (right : E.model = coverR I S T l h)
    (L : Driven S T (Book.Clear.first S T t) (.inl none) g G)
    (R : Driven S T (Book.Clear.first S T t) (.inr none) g E)
    (rows : RowPlan S T a b (Book.Clear.first S T t) g G)
    (cols : ColPlan S T a b (Book.Clear.first S T t) g E)
    (inj : Function.Injective a.addr)
    (u : Blade.Joint.Shift f g x y r)
    (fixedL : x G.label = f G.label) (fixedR : x E.label = f E.label)
    (flat : ∃ w, (y G.label).apex = (y E.label).atPoint w)
    (corners : Blade.Joint.Corners D j x y)
    (inside : Blade.Joint.PrivateInteriors D j x)
    (motion : FiniteDrawing.Motion D rule) : I.canReverse := by
  let v : HubPlan I S T g E G l h :=
    Book.Clear.hubPlan start small p different left right L.start R.start L.stop R.stop
  obtain ⟨w,⟨H⟩⟩ := ShadowRig.of_runs (a := a) (b := b) (p := home I)
    (P := universal x y r) (v.adjusted u fixedR fixedL)
    (rows.shifted u).read (cols.shifted u).read inj (rows.run_shift u) (cols.run_shift u)
  exact H.necessary corners inside flat (home_inside I).closed (home_done I) motion

#print axioms perturbed
end TriangleTree.Crossing.Strip
