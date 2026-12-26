import SolverBookPointLabels
import SolverBookAllowance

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

structure Passage (w : |δ| ≤ 3) (v : Blade I → ℝ) (θ : ℝ) : Prop where
  stage : Stage S T v
  start : 0 < θ
  stop : θ ≤ Real.pi
  phase : Narrow θ ∨ v = finish S T
  separate : ∀ i j, Separate S T w θ v i j

namespace Passage
variable {S T} {w : |δ| ≤ 3} (H : Passage S T w v θ)
include H

theorem left_support (i : A I) (j : Fin (rowTurns i+1)) (p : Triangle (rowChart S T w i) j P)
    (m : coords Q ∈ convexHull ℝ (vertices g)) (u : vertices g ⊆ rightPins S T)
    (meet : (swing (footL I S) (footR I T) θ).move (leftAt S i (v (.inl i)) P) = Q) :
    Shared ((rowChart S T w i).chain.face j) g P Q := by
  have k := row_cone S T w i p.contains (v (.inl i))
  have a : Narrow θ ∨ Front.depth r (leftAt S i (v (.inl i)) P) = 0 := by
    rcases H.phase with e|e
    · exact .inl e
    rw [e]
    exact .inr (row_plane S T w i p.contains)
  obtain ⟨l,z,b⟩ := row_touch (hinge_line S T) H.start H.stop k (right_set S T u) m a meet
  obtain ⟨r,c⟩ := row_pin H.stage w i j p l
  exact ⟨r.trans z.symm,subset_convexHull ℝ _ ⟨c,by rw [r]; exact b⟩⟩

theorem right_support (i : B I) (j : Fin (colTurns i+1)) (q : Triangle (colChart S T w i) j Q)
    (m : coords P ∈ convexHull ℝ (vertices f)) (u : vertices f ⊆ leftPins S T)
    (meet : (swing (footL I S) (footR I T) θ).move P = rightAt T i (v (.inr i)) Q) :
    Shared f ((colChart S T w i).chain.face j) P Q := by
  have k := col_cone S T w i q.contains (v (.inr i))
  have a : Narrow θ ∨ Front.depth r (rightAt T i (v (.inr i)) Q) = 0 := by
    rcases H.phase with e|e
    · exact .inl e
    rw [e]
    exact .inr (col_plane S T w i q.contains)
  obtain ⟨z,l,b⟩ := col_touch (hinge_line S T) H.start H.stop k (left_set S T u) m a meet
  obtain ⟨r,c⟩ := col_pin H.stage w i j q l
  apply Shared.symm
  exact ⟨r.trans z.symm,subset_convexHull ℝ _ ⟨c,by rw [r]; exact b⟩⟩

theorem meet (p : Left S T w v f P X) (q : Right S T w v g Q Y)
    (eq : (swing (footL I S) (footR I T) θ).move X = Y) : Shared f g P Q := by
  rcases p.casesOn with ⟨m,u,rfl⟩|⟨i,j,rfl,a,rfl⟩
  · rcases q.casesOn with ⟨m',u',rfl⟩|⟨i,j,rfl,b,rfl⟩
    · have k := hinge_line S T
      exact support_meet k (left_axis k (left_set S T u) m)
        (right_axis k (right_set S T u') m') H.start H.stop eq
    exact H.right_support i j b m u eq
  rcases q.casesOn with ⟨m,u,rfl⟩|⟨k,l,rfl,b,rfl⟩
  · exact H.left_support i j a m u eq
  exact (H.separate i k _ _ a.contains b.contains eq).elim

#print axioms meet
end Passage
end TriangleTree.Book.Clear
