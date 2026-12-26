import SolverRelayInterval
import SolverRelaySound

namespace Bridge.Workspace.Relay
open Complexity FiniteDrawing.FiniteZero Thom Sweep Set
open Param Param.Address SourceSpace SingleCut
open scoped Classical
noncomputable section
variable {X : Type} {D : Data X} (d : Sweeps D) (a : Live D)

def link (i j : Port d a) := accepts d (child d a i j) = true

theorem straight {i j : Port d a} (e : direct d a i j) : link d a i j := by
  rw [link,child,ite_eq_left e,finish]

abbrev SpaceAt (a : Live D) := Fin (D.n a.val.x) → ℝ

def cross (x y : SpaceAt a) :=
  ∃ i j : Port d a, both d a i j ∧ point d a i = x ∧ point d a j = y ∧ Reach (direct d a) i j

variable {d a}

theorem cross_trans {x y z : SpaceAt a} (p : cross d a x y) (q : cross d a y z) :
    cross d a x z := by
  obtain ⟨i,j,hi,ex,ey,l⟩ := p
  obtain ⟨k,m,hk,ey',ez,r⟩ := q
  exact ⟨i,m,⟨hi.1,hk.2⟩,ex,ez,l.trans (.step (.inr ⟨⟨hi.2,hk.1⟩,ey.trans ey'.symm⟩) r)⟩

def covered (d : Sweeps D) (a : Live D) (z : ℝ → SpaceAt a) (t : ℝ) :=
  z t ∈ sliceSet a.val.query t ∧
  Param.Fits (d a).M (degrees (d a).M (d a).N (d a).g) (d a).g t (z t)

theorem fine {z : ℝ → SpaceAt a} {l r : ℝ} (lt : l < r)
    (left : (d a).q.eval l = 0) (right : (d a).q.eval r = 0)
    (clear : ∀ t ∈ Ioo l r, (d a).q.eval t ≠ 0)
    (c : ContinuousOn z (Icc l r)) (ok : ∀ t ∈ Ioo l r, covered d a z t) :
    cross d a (z l) (z r) := by
  let b : Span (d a).q := ⟨⟨l,r,lt.le,left,right,clear⟩,lt⟩
  let u := Flexible.piece BandChoice.point BandChoice.point_mem (d a).atlas
    a.val.query.compact b
  obtain ⟨j,eq⟩ := realize u (z:=z) c (ok _ u.inside).1 (fun t ht => (ok t ht).2)
  let i : Tracks (d a) := .inr ⟨b,j⟩
  refine ⟨slot (d a) i false,slot (d a) i true,
    ⟨slot_ok _ _ _,slot_ok _ _ _⟩,?_,?_,.single (.inl rfl)⟩
  · exact (slot_point (d a) i false).trans (eq (show l ∈ Icc l r from ⟨le_rfl,lt.le⟩))
  · exact (slot_point (d a) i true).trans (eq (show r ∈ Icc l r from ⟨lt.le,le_rfl⟩))

#print axioms fine
end
end Bridge.Workspace.Relay
