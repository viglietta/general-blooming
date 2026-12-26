import SolverSampleClipSupport
import SolverSampleClipSides
import SolverSampleCommon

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
open FanSample.Clip (Interval)

def Divide (s t : Set Pt) :=
  ∃ f, LinearTest f ∧ (∀ p ∈ s, 0 ≤ f p ∧ (f p = 0 → p ∈ t)) ∧ (∀ p ∈ t, f p ≤ 0)

structure Mesh {Y : Type} (old : Set Pt) (edge small : Y → Set Pt) where
  triangles : Set Face
  stays : ∀ f ∈ triangles, vertices f ⊆ convexHull ℝ old
  ends : ∀ f ∈ triangles, ∀ i, ∀ y ∈ vertices f, y ∈ convexHull ℝ (edge i) → y ∈ small i
  splits : ∀ f ∈ triangles, ∀ g ∈ triangles, f = g ∨
    Divide (vertices f) (vertices g) ∨ Divide (vertices g) (vertices f)

theorem Mesh.contact {Y : Type} {old : Set Pt} {a b : Y → Set Pt} (M : Mesh old a b)
    {f g : Face} (l : f ∈ M.triangles) (k : g ∈ M.triangles)
    (u : coords P ∈ convexHull ℝ (vertices f)) (w : coords P ∈ convexHull ℝ (vertices g)) :
    Shared f g P P := by
  rcases M.splits f l g k with e|⟨_,i,j,z⟩|⟨_,i,j,z⟩
  · subst g; exact ⟨rfl,by rw [Set.inter_self]; exact u⟩
  · exact ⟨rfl,intersect i j z u w⟩
  exact ⟨rfl,by rw [Set.inter_comm]; exact intersect i j z w u⟩

section
variable (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I))) (w : |δ| ≤ 3)

abbrev RowMesh (s : A I → Interval) :=
  Mesh (leftPins S T)
    (fun i => edge (leftChain (K:=I) S) .left r (orderL I i).val)
    (fun i => base (rowTrim S T w i (s i)))

abbrev ColMesh (s : B I → Interval) :=
  Mesh (rightPins S T)
    (fun i => edge (rightChain (K:=I) T) .right r (orderR I i).val)
    (fun i => base (colTrim S T w i (s i)))

end

namespace Stage
variable (h : Stage S T v) (w : |δ| ≤ 3) {f : Face}
include h

theorem rowTriangle {s : A I → Interval} (M : RowMesh S T w s)
    (m : f ∈ M.triangles) (i : A I) (j : Fin (rowTurns i+1))
    (p : Triangle (rowTrim S T w i (s i)) j P)
    (u : coords (leftAt S i (v (.inl i)) P) ∈ convexHull ℝ (vertices f)) :
    Shared f ((rowTrim S T w i (s i)).chain.face j) (leftAt S i (v (.inl i)) P) P := by
  have a := h.limits (.inl i)
  obtain ⟨e,g⟩ := Clip.support (rows I) S (cols I) T .left (orderL I i).isLt
    (Junction.rowSurface S T w i (rowOld S T w i p.contains)) a.1 a.2
    (M.stays f m) (M.ends f m i) u
  change leftAt S i (v (.inl i)) P = P at e
  exact ⟨e,by rw [e]; exact refine_face _ j p.mem g⟩

theorem colTriangle {s : B I → Interval} (M : ColMesh S T w s)
    (m : f ∈ M.triangles) (i : B I) (j : Fin (colTurns i+1))
    (p : Triangle (colTrim S T w i (s i)) j P)
    (u : coords (rightAt T i (v (.inr i)) P) ∈ convexHull ℝ (vertices f)) :
    Shared f ((colTrim S T w i (s i)).chain.face j) (rightAt T i (v (.inr i)) P) P := by
  have a := h.limits (.inr i)
  obtain ⟨e,g⟩ := Clip.support (cols I) T (rows I) S .right (orderR I i).isLt
    (Junction.colSurface S T w i (colOld S T w i p.contains)) a.1 a.2
    (M.stays f m) (M.ends f m i) u
  change rightAt T i (v (.inr i)) P = P at e
  exact ⟨e,by rw [e]; exact refine_face _ j p.mem g⟩

#print axioms rowTriangle
#print axioms colTriangle
end Stage
end TriangleTree.Book.Clear
