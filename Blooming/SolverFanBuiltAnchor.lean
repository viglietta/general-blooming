import SolverFanMeshAnchor
import SolverFanTagPrivate
import SolverFanShiftBook
import SolverFanMeshSelected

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
variable {k : ℕ} {I : SingleCut.Instance k} {r δ θ : ℝ}
    {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}
    {z : |δ| ≤ 3} {F : CutBook I} {v : Blade I → ℝ} {i j : Tag I}

open Clear.Order.Layout (build realized PinsL PinsR)
open TriangleTree.Blade.Joint (Corner)
open TriangleTree.Deform (Marks Selected)
open CutBook (hubL hubR)
variable {e : Interval}

theorem left_hub (a : PinsL S T z e F.rows F.left) :
    F.placed S T z v θ (hubL I) = transport (ambient S T v θ (.inl none))
      (coverL I S T e.l e.u) := by
  rw [CutBook.placed,hubL,(F.leftName S T z _).1,(F.leftName S T z _).2,a.hub]

theorem right_hub (a : PinsR S T z e F.cols F.right) :
    F.placed S T z v θ (hubR I) = transport (ambient S T v θ (.inr none))
      (coverR I S T e.l e.u) := by
  rw [CutBook.placed,hubR,(F.rightName S T z _).1,(F.rightName S T z _).2,a.hub]

theorem hubs_agree (a : PinsL S T z e F.rows F.left)
    (b : PinsR S T z e F.cols F.right) :
    (F.placed S T z v θ (hubL I)).lo = (F.placed S T z v θ (hubR I)).lo ∧
    (F.placed S T z v θ (hubL I)).hi = (F.placed S T z v θ (hubR I)).hi := by
  rw [left_hub (F:=F) a,right_hub (F:=F) b]
  exact ⟨Clear.spine_hinge S T v θ e.l,Clear.spine_hinge S T v θ e.u⟩

variable {α β : Type} {K : Set (Set α)} {p q : α → SaddleShell.Point}
    {M : Marks α} {D : FiniteDrawing.Data β} {J : Tag I → β}
    {x y : Tag I → Face} {t : ℝ}

theorem built_anchor (pos : 0 < t) (small : t ≤ r^140)
    (f : Selected K p q ((build I S T).start S T z t) ((build I S T).stop S T z) x y D J)
    (a : f.N (hubR I) .hi = M.a) (b : f.N (hubR I) .lo = M.b)
    (c : f.N (hubR I) .apex = M.c) (d : f.N (hubL I) .apex = M.d) :
    M.Anchored p ∧ f.marked M (hubL I) ∧ f.marked M (hubR I) := by
  have u := realized I S T z
  have w (v : Blade I → ℝ) (θ : ℝ) :=
    hubs_agree (v:=v) (θ:=θ) (F:=build I S T) u.rows u.cols
  have l := w (Front.dial r (home I)) (first S T t)
  have h := w (finish S T) Real.pi
  refine ⟨?_,?_,?_⟩
  · unfold Marks.Anchored
    rw [← a,← b,← c,← d,← f.before,← f.before,← f.before,← f.before]
    exact hub_volume (f:=(build I S T).start S T z t (hubR I))
      (g:=(build I S T).start S T z t (hubL I)) I S T pos small (left_hub (F:=build I S T) u.rows)
      (right_hub (F:=build I S T) u.cols) ((built_proper I S T z t).1 _)
  · intro i
    cases i
    · exact .inr (.inr (.inr d))
    · exact .inr (.inl ((f.retained (hubL I) (hubR I) .lo .lo l.1 h.1).1.trans b))
    exact .inl ((f.retained (hubL I) (hubR I) .hi .hi l.2 h.2).1.trans a)
  intro i
  cases i
  · exact .inr (.inr (.inl c))
  · exact .inr (.inl b)
  exact .inl a

#print axioms built_anchor
end TriangleTree.Book.Output
