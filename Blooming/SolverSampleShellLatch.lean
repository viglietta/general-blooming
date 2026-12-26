import SolverSampleShellVisit

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample Layout Spread
set_option maxHeartbeats 340000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {k : ℕ} {I : SingleCut.Instance k} {μ : ℝ}

open Growth Growth.Cover Output Set
open TriangleTree.Blade.Joint (Corner)
open FanSample.Deck (vertices)
set_option synthInstance.maxHeartbeats 100000

namespace Bay

theorem left_kind (j : BorderL I) :
    kind (orderL I) (Border.left j) = (select I (.inr (.inl j))).1 := by
  have t := kind_rule (orderL I) (Border.left j)
  rcases j with i|_|(_|_)
  · have h : kind (orderL I) (Border.left (.inl i)) ≠ false := fun e => by
      have u := t.mp e
      dsimp [Border.left,Border.odd] at u
      omega
    exact Bool.eq_true_of_not_eq_false h
  · exact t.mpr (.inl rfl)
  · have h : kind (orderL I) (Border.left (.inr (.inr false))) ≠ false := fun e => by
      have u := t.mp e
      dsimp [Border.left] at u
      omega
    exact Bool.eq_true_of_not_eq_false h
  exact t.mpr (.inr rfl)

def value (b : Bool) (j : Fin 2) (c : Corner) :=
  let z := Casing.depth (Casing.rowPair (fun _ => false) (fun _ => true)
    false (Casing.orient b j) c)
  if b then 1-z else z

theorem lever (C : Casing I μ) (p : Outer I) (j : Fin 2) (c : Corner) :
    (station C (outer p)).leverage (c.get (C.surface (Rim.strip p j))) =
      value (select I p).1 j c := by
  rcases p with ((i|k)|(i|k))|(i|k)
  · exact Station.strip_load (C.rows i.1) none (Border.turn i.2) true j c
  · exact Station.strip_load (C.cols k.1) none (Border.turn k.2) false j c
  · exact Station.strip_load (C.rows i) none (Fin.last _) true j c
  · exact Station.strip_load (C.cols k) none (Fin.last _) false j c
  · change (Station.mk _ C.L none
      (some (kind (orderL I) (Border.left i),Border.left i))).leverage _ = _
    rw [left_kind]
    exact Station.strip_load C.L none (Border.left i) (select I (.inr (.inl i))).1 j c
  exact Station.strip_load C.R (some (link _)) (Border.right k) false j c

end Bay

namespace Casing

def index : Cut I → ℝ
  | .inl _ => 0
  | .inr _ => 1

theorem strip_index (p : Outer I) (j : Fin 2) (c : Corner) :
    index (cutIDs I (Rim.strip p j) c) = Bay.value (select I p).1 j c := by
  change index (rowPair (Rim.mount (select I) (edgeIDs I) p) (Rim.extra p)
    (select I p).1 j c) = _
  generalize (select I p).1 = b
  cases b <;> fin_cases j <;> cases c <;> norm_num
    [index,Bay.value,depth,orient,rowPair,Rim.mount,Rim.extra,Rim.name]

theorem core_index (t : Rim.Core (Tag I)) (c : Corner) :
    index (cutIDs I (.inl t) c) = 0 := by
  rcases t with (i|j)|i
  · rfl
  · fin_cases j <;> cases c <;> rfl
  rfl

end Casing

namespace Template
open Casing
variable (M : Template I) (f : M.Fits μ)

theorem lever_core (C : Casing I μ) (i : Piece I) (p : Point) :
    (Bay.station C (Bay.cover i)).leverage p = 0 := by
  rcases i with (i|j)|(i|j) <;> rfl

theorem latch (d : M.Room μ) {i : Skin I} {x : Cut I} (h : x ∈ (net I).corners i) :
    (M.station f i).leverage (M.parked f x) = Casing.index x := by
  rw [Cover.actual] at h
  obtain ⟨c,rfl⟩ := h
  rw [M.physical f d]
  rcases i with j|⟨p,j⟩
  · rw [core_index]
    rcases j with (i|j)|i
    · exact lever_core _ (piece I i) _
    · rfl
    exact lever_core _ (piece I i) _
  exact (Bay.lever (M.wrap f) p j c).trans (strip_index p j c).symm

#print axioms latch
end Template
end TriangleTree.Book.Jacket
