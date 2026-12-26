import SolverSampleFence
import SolverSampleLine

noncomputable section
namespace TriangleTree.FanSample.Chart
open Deck (vertices)
set_option maxHeartbeats 325000
variable {m : ℕ} (C : Chart m) {i j : Fin (m+1)}

private theorem forward_face (l : i < j) {x : SaddleShell.Point}
    (m : x ∈ vertices (C.chain.face j)) : 0 ≤ C.test (C.sample i) x := by
  rcases m with rfl|rfl|h
  · change 0 ≤ area C.side C.apex (C.sample i) C.apex
    simp [area]
  · exact C.sign_test l
  rw [show x = (C.chain.face j).hi from h]
  exact (C.turn i j l).le

private theorem backward_face (i : Fin (m+1)) {x : SaddleShell.Point}
    (m : x ∈ vertices (C.chain.face i)) : C.test (C.sample i) x ≤ 0 := by
  rcases m with rfl|rfl|h
  · change area C.side C.apex (C.sample i) C.apex ≤ 0
    simp [area]
  · exact (C.behind i).le
  rw [show x = (C.chain.face i).hi from h]
  exact (C.diagonal _).le

theorem unique (s : vertices (C.chain.face i) ⊆ vertices (C.chain.face j)) : j = i := by
  rcases lt_trichotomy i j with l|e|l
  · have h : (C.chain.face i).lo ∈ vertices (C.chain.face j) := s (.inr (.inl rfl))
    have neg : C.test (C.sample i) (C.chain.face i).lo < 0 := C.behind i
    exact (neg.not_ge (C.forward_face l h)).elim
  · exact e.symm
  have h : (C.chain.face i).hi ∈ vertices (C.chain.face j) := s (.inr (.inr rfl))
  have pos : 0 < C.test (C.sample j) (C.chain.face i).hi := C.turn j i l
  exact (pos.not_ge (C.backward_face j h)).elim

#print axioms unique
end TriangleTree.FanSample.Chart
