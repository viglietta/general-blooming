import SolverSampleClipCross
import SolverSampleClipMesh
import SolverSampleClipStrict

noncomputable section
namespace TriangleTree.Book.Clear
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin (V Side coords)
open SaddleMount
open Crossing FanSample
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

open Comparisons Comparisons.Wing
variable {n : ℕ} {I : SingleCut.Instance n} {r δ : ℝ}
    {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}
    {v : Blade I → ℝ} {P Q : V}

open Attach Deck
namespace Order
variable {Y : Type} {d : Side} {a b : V} {s : Clip.Interval}
    {m : ℕ} {u : Fin m → Pt}

def Listed (u : Fin m → Pt) (A : Set Pt) := ∃ a b, a < b ∧ A = {u a,u b}

structure Panel (d : Side) (hull seam : Set Pt) (bars : Y → Set Pt) where
  size : ℕ
  corner : Fin size → Pt
  faces : Set Face
  turns : Edges d corner
  within : ∀ i, corner i ∈ convexHull ℝ hull
  labels : ∀ f ∈ faces, vertices f ⊆ Set.range corner
  mounting : ∀ i, Listed corner (bars i)
  spine : Listed corner seam
  arcs : ∀ f ∈ faces, ∀ g ∈ faces, f = g ∨
    Arc corner (vertices f) (vertices g) ∨ Arc corner (vertices g) (vertices f)

theorem lineMarks (p : Listed u (Bevel.ends s a b)) : Marks u (pins a b) (Bevel.ends s a b) := by
  exact ⟨p,⟨_,_,rfl⟩,Bevel.inside s⟩

variable {w : |δ| ≤ 3} {l : A I → Clip.Interval} {t : B I → Clip.Interval}

abbrev LeftPage (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))
    (w : |δ| ≤ 3) (s : Clip.Interval) (l : A I → Clip.Interval) :=
  Panel .left (leftPins S T) (Bevel.ends s (footL I S) (footR I T))
    (fun i => base (rowTrim S T w i (l i)))

abbrev RightPage (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))
    (w : |δ| ≤ 3) (s : Clip.Interval) (t : B I → Clip.Interval) :=
  Panel .right (rightPins S T) (Bevel.ends s (footL I S) (footR I T))
    (fun i => base (colTrim S T w i (t i)))

variable (L : LeftPage S T w s l) (R : RightPage S T w s t)

def leftMesh : RowMesh S T w l :=
  mesh .left L.corner (all _ _ L.turns) L.faces L.within L.labels
    (fun i => ⟨L.mounting i,⟨_,_,rfl⟩,
      Clip.shorter (rowChart S T w i) (l i) (rowCycle S T w i)⟩) L.arcs

def rightMesh : ColMesh S T w t :=
  mesh .right R.corner (all _ _ R.turns) R.faces R.within R.labels
    (fun i => ⟨R.mounting i,⟨_,_,rfl⟩,by
      rw [← Stage.colBase w S T i]
      exact Clip.shorter _ _ _⟩) R.arcs

def trimmed (lo : 0 < s.l) (hi : s.u < 1) (rows : ∀ i, (l i).u < 1) (cols : ∀ i, 0 < (t i).l) :
    Trims (leftMesh L) (rightMesh R) where
  spine := s
  first := lo
  last := hi
  rows := rows
  cols := cols
  left f v := covered .left _ (all _ _ L.turns) (lineMarks L.spine) (L.labels f v)
  right f v := covered .right _ (all _ _ R.turns) (lineMarks R.spine) (R.labels f v)

#print axioms trimmed
end Order
end TriangleTree.Book.Clear
