import SolverBookOnly
import SolverBookFinish
import SolverSampleLifts

noncomputable section
namespace TriangleTree.Book.Clear
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin (V Side coords)
open SaddleMount
open Crossing FanSample
open scoped Classical
set_option maxHeartbeats 165000
set_option synthInstance.maxSize 512

open Comparisons Comparisons.Wing
variable {n : ℕ} {I : SingleCut.Instance n} {r : ℝ}
    (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))

open Attach Deck

variable {δ : ℝ} {P Q X Y : V} {v : Blade I → ℝ} {f g : Face} {θ : ℝ}

theorem hinge_line : Spine r (footL I S) (footR I T) :=
  ⟨binding I S T,vertex_on _ _ _ _,vertex_on _ _ _ _⟩

theorem left_set {L : Set Pt} (u : L ⊆ leftPins S T) :
    LeftPins r (footL I S) (footR I T) L := by
  intro x m
  rcases u m with e|⟨j,h,e⟩
  · rw [e]
    exact ⟨(hinge_line S T).stop,.inl rfl⟩
  rw [e]
  exact ⟨vertex_on _ _ _ _,.inr (station_strip (rows I) S .left h)⟩

theorem right_set {R : Set Pt} (u : R ⊆ rightPins S T) :
    RightPins r (footL I S) (footR I T) R := by
  intro x m
  rcases u m with e|⟨j,h,e⟩
  · rw [e]
    exact ⟨(hinge_line S T).start,.inl rfl⟩
  rw [e]
  exact ⟨vertex_on _ _ _ _,.inr (station_strip (cols I) T .right h)⟩

variable {S T} (s : Stage S T v) (w : |δ| ≤ 3)

include s in
theorem row_pin (i : A I) (j : Fin (rowTurns i+1)) (p : Triangle (rowChart S T w i) j P)
    (x : leftAt S i (v (.inl i)) P = footL I S) :
    P = footL I S ∧ coords P ∈ vertices ((rowChart S T w i).chain.face j) := by
  have u : ({coords (footL I S)} : Set Pt) ⊆ leftPins S T := by
    rintro z e
    rw [Set.mem_singleton_iff] at e
    rw [e]
    exact .inr (has_foot _ _ _)
  obtain ⟨e,g⟩ := s.rowSupport w i j p u (by rw [x,convexHull_singleton]; exact rfl)
  have a := e.symm.trans x
  rw [Set.inter_comm] at g
  refine ⟨a,Deck.endpoint (a:=coords (footL I S)) (b:=coords (footL I S))
    (.inl (congrArg coords a)) ?_⟩
  simpa using g

include s in
theorem col_pin (i : B I) (j : Fin (colTurns i+1)) (p : Triangle (colChart S T w i) j P)
    (x : rightAt T i (v (.inr i)) P = footR I T) :
    P = footR I T ∧ coords P ∈ vertices ((colChart S T w i).chain.face j) := by
  have u : ({coords (footR I T)} : Set Pt) ⊆ rightPins S T := by
    rintro z e
    rw [Set.mem_singleton_iff] at e
    rw [e]
    exact .inr (has_foot _ _ _)
  obtain ⟨e,g⟩ := s.colSupport w i j p u (by rw [x,convexHull_singleton]; exact rfl)
  have a := e.symm.trans x
  rw [Set.inter_comm] at g
  refine ⟨a,Deck.endpoint (a:=coords (footR I T)) (b:=coords (footR I T))
    (.inl (congrArg coords a)) ?_⟩
  simpa using g

#print axioms row_pin
#print axioms col_pin
end TriangleTree.Book.Clear
