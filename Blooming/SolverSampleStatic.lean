import SolverSampleLocks
import SolverSampleStage
import SolverSampleBase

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

def leftPins (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I))) :=
  insert (foot (rightChain (K:=I) T) .right r) (stations (leftChain (K:=I) S) .left r)

def rightPins (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I))) :=
  insert (foot (leftChain (K:=I) S) .left r) (stations (rightChain (K:=I) T) .right r)

def Triangle {m : ℕ} (C : Chart m) (j : Fin (m+1)) (P : V) :=
  ∃ (w : Weights), FanSample.Closed w ∧ P = SaddleKin.point ((C.chain.face j).atPoint w)

namespace Triangle
variable {m : ℕ} {C : Chart m} {j : Fin (m+1)}

theorem contains (h : Triangle C j P) : C.contains P := ⟨j,h⟩

theorem mem (h : Triangle C j P) :
    coords P ∈ convexHull ℝ (vertices (C.chain.face j)) := by
  obtain ⟨w,⟨a,b,l⟩,rfl⟩ := h
  exact atPoint_mem _ a b l

end Triangle
namespace Stage

variable (h : Stage S T v) (w : |δ| ≤ 3) {t : Set Pt}

theorem rowBase (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))
    (i : A I) : base (rowChart S T w i) = edge (leftChain (K:=I) S) .left r (orderL I i).val :=
  rfl

theorem colBase (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))
    (i : B I) : base (colChart S T w i) = edge (rightChain (K:=I) T) .right r (orderR I i).val := by
  unfold edge
  rw [Set.pair_comm]
  rfl

include h

theorem rowSupport (i : A I) (j : Fin (rowTurns i+1)) (p : Triangle (rowChart S T w i) j P)
    (u : t ⊆ leftPins S T) (a : coords (leftAt S i (v (.inl i)) P) ∈ convexHull ℝ t) :
    leftAt S i (v (.inl i)) P = P ∧
      coords P ∈ convexHull ℝ (t ∩ vertices ((rowChart S T w i).chain.face j)) := by
  obtain ⟨x,y⟩ := h.limits (.inl i)
  obtain ⟨e,g⟩ := same_support .left (rows I) S (cols I) T (orderL I i).isLt
    (Junction.rowSurface S T w i p.contains) x y u a
  exact ⟨e,refine_face _ j p.mem g⟩

theorem colSupport (i : B I) (j : Fin (colTurns i+1)) (p : Triangle (colChart S T w i) j P)
    (u : t ⊆ rightPins S T) (a : coords (rightAt T i (v (.inr i)) P) ∈ convexHull ℝ t) :
    rightAt T i (v (.inr i)) P = P ∧
      coords P ∈ convexHull ℝ (t ∩ vertices ((colChart S T w i).chain.face j)) := by
  obtain ⟨x,y⟩ := h.limits (.inr i)
  obtain ⟨e,g⟩ := same_support .right (cols I) T (rows I) S (orderR I i).isLt
    (Junction.colSurface S T w i p.contains) x y u a
  refine ⟨e,refine_face _ j p.mem ?_⟩
  rw [colBase]
  exact g

#print axioms rowSupport
#print axioms colSupport
end Stage
end TriangleTree.Book.Clear
