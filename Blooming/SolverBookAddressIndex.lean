import SolverBookAddressSwap
import SolverFanBallCut

noncomputable section
namespace TriangleTree.Book.Development.Address
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge.GateInit
open FiniteDrawing.Compile.Serial (Computes)
open Bridge.Emit (ones)
open Serial (Layout labels code Listed)
open Output (family plus)
open Growth (Rooted)
open scoped Classical
set_option maxHeartbeats 210000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096
variable {X : Type} {s : X → Word}

open Comparisons Comparisons.Wing FanSample
open Growth
open Output (Tag Fans RowFan ColFan RowPages ColPages Body Boundary Supports Pages)
open SaddleKin (Side)
open Clear.Order.Layout (Tile Tags spine encode decode extra)
open Balance.Zigzag (Cut)
open Bridge
variable {n : X → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    (h : Computes s (fun x => NCLWord.encode (I x))) (ord : ∀ x, Serial.Policy (I x))
open Blade.Joint (Corner)
open Jacket
open Clear.Order.Layout (indices Span rep upper)

def pick (c : Corner) (u : Span) :=
  match c with
  | .apex => u.a
  | .lo => u.b
  | .hi => u.c

structure SpanCode (s : X → Word) (u : X → Span) : Prop where
  a : Count s (fun x => (u x).a)
  b : Count s (fun x => (u x).b)
  c : Count s (fun x => (u x).c)

variable {m l : X → ℕ} {D : X → Type}

theorem node_val {d : ℕ} {E : Type} (u : Fill.Mesh E d) (i : E) (c : Corner) :
    (Casing.node u i c).val = pick c (u.tile i) := by
  obtain ⟨a,b,e⟩ := u.ordered i
  cases c <;> apply Fill.index_value <;> omega

theorem SpanCode.node {u : ∀ x, Fill.Mesh (D x) (m x)} {i : ∀ x, D x}
    (a : SpanCode s (fun x => (u x).tile (i x))) (c : Corner) :
    Count s (fun x => (Casing.node (u x) (i x) c).val) := by
  simp only [node_val]
  cases c
  · exact a.a
  · exact a.b
  exact a.c

theorem rep_cost (d : Side) (u : Count s m) (v : Count s l) :
    Count s (fun x => rep d (m x) (l x)) := by
  have b : Count s (fun x => upper d (m x)) := by
    cases d
    · exact Count.add (Count.mul (Count.const _ 2) u) (Count.const _ 1)
    exact Count.mul (Count.const _ 2) u
  exact Count.branch (Count.lt v u) (Count.mul (Count.const _ 2) v) b

theorem choose_span {u : X → Span} (c : Corner) (a : SpanCode s u) :
    Count s (fun x => pick c (u x)) := by
  cases c
  · exact a.a
  · exact a.b
  exact a.c

theorem cap_span (v : Count s l) : SpanCode s (fun x => ⟨0,l x,l x+1⟩) :=
  ⟨Count.const _ 0,v,Count.add v (Count.const _ 1)⟩

theorem wing_span (d : Side) (a : Count s m) {i : ∀ x, Cut (m x)}
    (v : Count s (fun x => (i x).val)) :
    SpanCode s (fun x => indices (Tile.wing (d:=d) (i x))) := by
  have l := Count.half (Count.add v (Count.const _ 1))
  have y := Count.sub a (Count.half v)
  have b := Count.branch (Count.eq (Count.parity v) (Count.const _ 0))
    (Count.add l (Count.const _ 1)) (Count.sub y (Count.const _ 1))
  exact ⟨rep_cost d a l,rep_cost d a b,rep_cost d a y⟩

theorem bar_span (d : Side) (a : Count s m) {i : ∀ x, Fin (m x)}
    (v : Count s (fun x => (i x).val)) :
    SpanCode s (fun x => indices (Tile.bar (d:=d) (i x))) := by
  have b := Count.mul (Count.const _ 2) v
  exact ⟨b,Count.add b (Count.const _ 1),rep_cost d a (Count.add v (Count.const _ 1))⟩

theorem final_span (a : Count s m) (d : Side) (b : Bool) :
    SpanCode s (fun x => indices (extra d (m x) b)) := by
  have h := Count.mul (Count.const _ 2) a
  cases b
  · cases d
    · exact ⟨Count.sub h (Count.const _ 1),h,Count.add h (Count.const _ 1)⟩
    exact cap_span (Count.add h (Count.const _ 1))
  exact cap_span (Count.add h (Count.const _ 2))

theorem indices_read (d : Side) (a : Count s m) (c : Corner) :
    Read (A:=fun x => Tile d (m x)) s (fun _ i => ones (pick c (indices i))) := by
  refine via (B:=fun x => Tags (m x)) (fun x => Clear.Order.Layout.equiv d (m x))
    (fun _ _ => rfl) _ ?_
  refine either (s:=s) (A:=fun x => Option (Cut (m x))) (B:=fun x => Fin (m x) ⊕ Bool)
    _ ?_ ?_
  · refine via (B:=fun x => Cut (m x) ⊕ Fin 1) (fun _ => Serial.opt) (fun _ _ => rfl) _ ?_
    refine either (s:=s) (A:=fun x => Cut (m x)) (B:=fun _ => Fin 1) _ ?_ ?_
    · let e := labels (fun x => Cut (m x))
      exact choose_span c (wing_span d (a.weaken e) (i:=fun y => y.2) (Computes.inner s e))
    have b := Count.mul (Count.const _ 2) (a.weaken (labels (fun _ => Fin 1)))
    cases d
    · exact choose_span c (cap_span (Count.add b (Count.const _ 1)))
    exact choose_span c (cap_span b)
  refine either (s:=s) (A:=fun x => Fin (m x)) (B:=fun _ => Bool) _ ?_ ?_
  · let e := labels (fun x => Fin (m x))
    exact choose_span c (bar_span d (a.weaken e) (i:=fun y => y.2) (Computes.inner s e))
  let e := labels (fun _ : X => Bool)
  apply ((Computes.inner s e).choose (choose_span c (final_span (a.weaken e) d true))
    (choose_span c (final_span (a.weaken e) d false))).change
  rintro ⟨x,b⟩
  cases b <;> rfl

theorem support_index (d : Side) (a : Count s m) (w : ∀ x, 0 < m x)
    {j : ∀ x, Tile d (m x)} (b : Computes s (fun x => code (j x))) (c : Corner) :
    Count s (fun x => (Casing.node (Fill.hubs d (w x)) (j x) c).val) := by
  simp only [node_val]
  exact (indices_read d a c).lift (fun x => ⟨x,j x⟩) ((Computes.source s).pair b)

theorem ray_index {j : ∀ x, Fin (m x+1)} (b : Count s (fun x => (j x).val)) (c : Corner) :
    Count s (fun x => (Casing.node (Fill.rays (n:=m x+2) (by omega)) (j x) c).val) := by
  simp only [node_val]
  exact choose_span (u:=fun x => ⟨0,(j x).val+1,(j x).val+2⟩)
    c ⟨Count.const _ 0,Count.add b (Count.const _ 1),Count.add b (Count.const _ 2)⟩

#print axioms support_index
#print axioms ray_index
end TriangleTree.Book.Development.Address
