import SolverFanPlanRig
import SolverFanPlanRegistry
import SolverFanPlanRun

noncomputable section
namespace TriangleTree.Crossing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing Book.Attach Balance.Zigzag
open Book.Attach.Backbone (direction moment)
open SaddleKin (V coords)
open Blade.Joint (Corners Entry World Shared)
open FanSample (bound rowChart colChart)
open scoped Classical
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {ι α : Type} {f g : ι → Face} {D : FiniteDrawing.Data α}
    {rule : SaddleShell.ContactPolicy} {j : ι → α}
    {k : ℕ} {I : SingleCut.Instance k} {r : ℝ}
    {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}
    {E G : Entry f} {l h : ℝ}

variable {p : Data I} {a : Fans.Layout I ι} {b : BoardSize I r (bound I)}

variable {J : Type} {W cost : ℝ} {P : Blade.Joint.Plan f g J W cost}
    {v : P.Display (r^47)}

open FanSample (rowTurns colTurns)
open Blade.Joint.Plan (Panel Run Display)

abbrev RowLabels (I : SingleCut.Instance k) := Σ i : A I, Fin (rowTurns i + 1)
abbrev ColLabels (I : SingleCut.Instance k) := Σ j : B I, Fin (colTurns j + 1)

def Fans.Layout.addr (a : Fans.Layout I ι) : RowLabels I ⊕ ColLabels I → ι
  | .inl x => a.addrL x.1 x.2
  | .inr x => a.addrR x.1 x.2

theorem Fans.Layout.injective (a : Fans.Layout I ι)
    (L : Function.Injective fun x : RowLabels I => a.addrL x.1 x.2)
    (R : Function.Injective fun x : ColLabels I => a.addrR x.1 x.2) :
    Function.Injective a.addr := by
  rintro (x|x) (y|y) e
  · exact congrArg Sum.inl (L e)
  · exact (a.separate _ _ _ _ e).elim
  · exact (a.separate _ _ _ _ e.symm).elim
  exact congrArg Sum.inr (R e)

namespace ShadowRig

theorem of_runs (u : HubPlan I S T g E G l h)
    (L : ShadowPage P (leftChain (K:=I) S) .left r (orderL I)
      (rowAxis S) (rowOrigin S) G (FreeNet.readL p))
    (R : ShadowPage P (rightChain (K:=I) T) .right r (orderR I)
      (colAxis T) (colOrigin T) E (FreeNet.readR p))
    (inj : Function.Injective a.addr)
    (rows : ∀ i, Run P (r^47) G (L.blade i) (rowChart S T b.modest i).chain (a.addrL i))
    (cols : ∀ i, Run P (r^47) E (R.blade i) (colChart S T b.modest i).chain (a.addrR i)) :
    ∃ w : P.Display (r^47), Nonempty (ShadowRig a b p u w) := by
  let panel : RowLabels I ⊕ ColLabels I → Panel f J := Sum.elim
    (fun x => (rows x.1).item x.2) (fun x => (cols x.1).item x.2)
  have good (i) : P.Fits (r^47) (a.addr i) (panel i) := by
    cases i with
    | inl x => exact (rows x.1).fits x.2
    | inr x => exact (cols x.1).fits x.2
  let w := Display.register (panel := panel) inj good
  refine ⟨w,⟨⟨L,R,fun i => (rows i).showIn w ?_,fun i => (cols i).showIn w ?_⟩⟩⟩
  · exact fun n => Display.register_at (panel := panel) inj good (.inl ⟨i,n⟩)
  exact fun n => Display.register_at (panel := panel) inj good (.inr ⟨i,n⟩)

#print axioms of_runs
end ShadowRig
end TriangleTree.Crossing
