import SolverBookHingeGrid
import SolverSampleShellLatch

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample Layout Spread
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {k : ℕ} {I : SingleCut.Instance k} {μ : ℝ}
open HingeTurn

open Growth Growth.Cover Output Set
open TriangleTree.Blade.Joint (Corner)
open Joint (endVal)
set_option synthInstance.maxHeartbeats 100000

open Casing
namespace Template.Track
variable (M : Template I) (f : M.Fits μ) (D : Track I)
  (d : M.Room μ) (e : M.Bonded f D)

include d e

theorem anchor (p : Outer I) (j : Fin 2) (b : Bool)
    (h : Rim.mount (select I) (edgeIDs I) p b ∈ (net I).corners (Rim.strip p j)) :
    let i : Skin I := Rim.strip p j
    let x := Rim.mount (select I) (edgeIDs I) p b
    (D.after M f i).f (M.parked f x) = D.location M f x := by
  let i : Skin I := Rim.strip p j
  let x := Rim.mount (select I) (edgeIDs I) p b
  have l : (M.station f i).leverage (M.parked f x) = 0 := M.latch f d h
  have t : (M.travel f i 1).f (M.parked f x) = M.parked f x :=
    Station.still l (M.carries f d i (subset_convexHull ℝ _ ⟨x,h,rfl⟩))
      ⟨zero_le_one,le_rfl⟩
  change D.shift M f (depth (select I p).1) (Bay.outer p)
    ((M.travel f i 1).f (M.parked f x)) = _
  rw [t,D.shift_strip]
  exact D.moves M f d e (select I p).2 (select I p).1 (edgeIDs I p b) (on_rim I p _)

theorem attached (p : Outer I) (j : Fin 2) {x : Casing.Cut I}
    (h : x ∈ (net I).corners (Rim.strip p j)) :
    (D.after M f (Rim.strip p j)).f (M.parked f x) = D.location M f x := by
  have aux : x ∈ Rim.pair (Rim.mount (select I) (edgeIDs I) p) (Rim.extra p) j := h
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl|rfl
  · rcases aux with rfl|rfl|rfl
    · exact D.anchor M f d e p 0 false h
    · exact D.anchor M f d e p 0 true h
    rfl
  rcases aux with rfl|rfl|rfl
  · exact D.anchor M f d e p 1 false h
  · rfl
  rfl

theorem carry (i : Skin I) {x : Casing.Cut I} (h : x ∈ (net I).corners i) :
    (D.after M f i).f (M.parked f x) = D.location M f x := by
  rcases i with i|⟨p,j⟩
  · rw [Cover.actual] at h
    obtain ⟨c,rfl⟩ := h
    rcases i with (i|j)|i
    · change D.shift M f 0 (Bay.cover (piece I i)) ((M.travel f (.inl (.inl (.inl i))) 1).f _) = _
      rw [M.hold]
      exact D.moves M f d e i false (faceIDs I i c) ⟨c,rfl⟩
    · exact D.bridge M f d e j c
    change D.shift M f 1 (Bay.cover (piece I i)) ((M.travel f (.inl (.inr i)) 1).f _) = _
    rw [M.hold]
    exact D.moves M f d e i true (faceIDs I i c) ⟨c,rfl⟩
  exact D.attached M f d e p j h

#print axioms carry
end Template.Track
end TriangleTree.Book.Jacket
