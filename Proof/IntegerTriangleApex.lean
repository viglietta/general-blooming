import IntegerTriangleHub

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

structure ApexPlan (I : SingleCut.Instance k)
    (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))
    (g : ι → Face) (E G : Entry f) (l h : ℝ) where
  hubs : HubPair r (footL I S) (footR I T)
  left : G.model = hubs.left l h
  right : E.model = hubs.right l h
  distinct : G.label ≠ E.label
  start : Spin
  valid : Spin.valid (direction (footL I S) (footR I T)) start
  near : 0 ≤ 1-start.2
  lower : 0 ≤ moment (footL I S) (footR I T)*start.1/unit r
  upper : moment (footL I S) (footR I T)*start.1/unit r ≤ 1
  order : l < h
  lo : (g E.label).lo = (g G.label).lo
  hi : (g E.label).hi = (g G.label).hi
  initial : ∀ q : V, G.start.f (coords q) = E.start.f (coords
    (turnAt (direction (footL I S) (footR I T)) start (footL I S) q))

namespace ApexPlan
variable (u : ApexPlan I S T g E G l h) (d : Corners D j f g)
    (M : FiniteDrawing.Motion D rule)

include u in
theorem rim_match (v : ℝ) :
    E.start.f (coords (rim I S T v)) = G.start.f (coords (rim I S T v)) := by
  have w : Blade.Joint.line (direction (footL I S) (footR I T)) (footL I S)
      (v * Backbone.span (footL I S) (footR I T)) = coords (rim I S T v) :=
    Blade.Joint.trim_line (binding I S T) v
  rw [← w]
  have y := u.initial (SaddleKin.add (footL I S)
    (SaddleKin.sm (v * Backbone.span (footL I S) (footR I T))
      (direction (footL I S) (footR I T))))
  rw [Blade.Joint.spin_fixed] at y
  exact y.symm

def read : Center I S T (d.frame M E) (d.frame M G) Blade.Joint.zero l h where
  start := u.start
  valid := u.valid
  near := u.near
  lower := u.lower
  upper := u.upper
  order := u.order
  fixed := d.cont M E
  swing := d.cont M G
  pinL := d.seam M (e := E) (f := G)
    ⟨.lo,.lo,congrArg Face.lo u.right,congrArg Face.lo u.left,u.lo⟩ (u.rim_match l)
  pinH := d.seam M (e := E) (f := G)
    ⟨.hi,.hi,congrArg Face.hi u.right,congrArg Face.hi u.left,u.hi⟩ (u.rim_match h)
  initial q := by rw [d.origin,d.origin]; exact u.initial q

end ApexPlan
end TriangleTree.Crossing

end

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

structure ApexRig (a : Fans.Layout I ι) (b : BoardSize I r (bound I))
    (p : Data I) (u : ApexPlan I S T g E G l h) (v : P.Display (r^47)) where
  left : ShadowPage P (leftChain (K:=I) S) .left r (orderL I)
    (rowAxis S) (rowOrigin S) G (FreeNet.readL p)
  right : ShadowPage P (rightChain (K:=I) T) .right r (orderR I)
    (colAxis T) (colOrigin T) E (FreeNet.readR p)
  row : ∀ i, Blade.Joint.Plan.Fan v G (left.blade i)
    (rowChart S T b.modest i).chain (a.addrL i)
  col : ∀ i, Blade.Joint.Plan.Fan v E (right.blade i)
    (colChart S T b.modest i).chain (a.addrR i)

namespace ApexRig
local instance : PreconnectedSpace Blade.Joint.Time :=
  isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc

variable {u : ApexPlan I S T g E G l h} (B : ApexRig a b p u v)
    (d : Corners D j f g) (M : FiniteDrawing.Motion D rule)

def rig : Rig a (v.screen d M) b (B.left.read d M) (B.right.read d M) where
  reading := ⟨v.moving d M,fun x i => (B.row i).linked d M x,
    fun x i => (B.col i).linked d M x,fun x i => (B.row i).same d M x,
    fun x i => (B.col i).same d M x⟩
  hubL := G.label
  hubR := E.label
  distinct := u.distinct
  rootL x i := (B.row i).first d M x
  rootR x i := (B.col i).first d M x
  startL i := (B.row i).initial d M
  startR i := (B.col i).initial d M

include B d in
theorem necessary (clean : Blade.Joint.PrivateInteriors D j f)
    (flat : ∃ w, (g G.label).apex = (g E.label).atPoint w)
    (start : ClosedBox p) (init : Completes (bits p) (FreeNet.Distributed.Twelve.init I))
    (motion : FiniteDrawing.Motion D rule) : I.canReverse := by
  refine (B.rig d motion).hubsNecessary (t := Blade.Joint.four) u.hubs (u.read d motion)
    (World motion j f) (v.near d motion (pow_nonneg b.pos.le 47))
    ?_ ?_ ?_ (d.safe motion clean) start init
  · intro x
    exact (d.located motion G x).trans (congrArg (transport (d.frame motion G x)) u.left)
  · intro x
    exact (d.located motion E x).trans (congrArg (transport (d.frame motion E x)) u.right)
  · change ∃ w, (World motion j f Blade.Joint.four G.label).apex =
      (World motion j f Blade.Joint.four E.label).atPoint w
    rw [d.finish,d.finish]
    exact flat

end ApexRig
end TriangleTree.Crossing

end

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

namespace ApexRig

theorem of_runs (u : ApexPlan I S T g E G l h)
    (L : ShadowPage P (leftChain (K:=I) S) .left r (orderL I)
      (rowAxis S) (rowOrigin S) G (FreeNet.readL p))
    (R : ShadowPage P (rightChain (K:=I) T) .right r (orderR I)
      (colAxis T) (colOrigin T) E (FreeNet.readR p))
    (inj : Function.Injective a.addr)
    (rows : ∀ i, Run P (r^47) G (L.blade i) (rowChart S T b.modest i).chain (a.addrL i))
    (cols : ∀ i, Run P (r^47) E (R.blade i) (colChart S T b.modest i).chain (a.addrR i)) :
    ∃ w : P.Display (r^47), Nonempty (ApexRig a b p u w) := by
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

end ApexRig
end TriangleTree.Crossing

end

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

theorem perturbedApex (start : 0 < t) (small : t ≤ r^140) (p : l < h)
    (different : G.label ≠ E.label)
    (left : G.model = coverL I S T l h) (right : E.model = coverR I S T l h)
    (L : Driven S T (Book.Clear.first S T t) (.inl none) g G)
    (R : Driven S T (Book.Clear.first S T t) (.inr none) g E)
    (rows : RowPlan S T a b (Book.Clear.first S T t) g G)
    (cols : ColPlan S T a b (Book.Clear.first S T t) g E)
    (inj : Function.Injective a.addr)
    (u : Blade.Joint.Shift f g x y r)
    (P : HubPair r (footL I S) (footR I T)) {l' h' : ℝ} (lt' : l' < h')
    (fixedL : (G.adjust x).model = P.left l' h')
    (fixedR : (E.adjust x).model = P.right l' h')
    (flat : ∃ w, (y G.label).apex = (y E.label).atPoint w)
    (corners : Blade.Joint.Corners D j x y)
    (inside : Blade.Joint.PrivateInteriors D j x)
    (motion : FiniteDrawing.Motion D rule) : I.canReverse := by
  let v : HubPlan I S T g E G l h :=
    Book.Clear.hubPlan start small p different left right L.start R.start L.stop R.stop
  let c : ApexPlan I S T y (E.adjust x) (G.adjust x) l' h' :=
    ⟨P,fixedL,fixedR,different,v.start,v.valid,v.near,v.lower,v.upper,lt',
      (u.retains E.label G.label .lo .lo v.start_lo v.lo).2,
      (u.retains E.label G.label .hi .hi v.start_hi v.hi).2,v.initial⟩
  obtain ⟨w,⟨H⟩⟩ := ApexRig.of_runs (a := a) (b := b) (p := home I)
    (P := universal x y r) c
    (rows.shifted u).read (cols.shifted u).read inj (rows.run_shift u) (cols.run_shift u)
  exact H.necessary corners inside flat (home_inside I).closed (home_done I) motion

end TriangleTree.Crossing.Strip

end

#print axioms TriangleTree.Crossing.Strip.perturbedApex
