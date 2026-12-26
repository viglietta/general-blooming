import SolverBookWeights
import SolverBookGlide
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

abbrev Key (I : SingleCut.Instance n) := Option (A I) ⊕ Option (B I)

def assigned (w : |δ| ≤ 3) : Key I → Face → Prop
  | .inl none, f => Plate (leftChain (K:=I) S) .left r (footR I T) f
  | .inr none, f => Plate (rightChain (K:=I) T) .right r (footL I S) f
  | .inl (some i), f => ∃ j, f = (rowChart S T w i).chain.face j
  | .inr (some i), f => ∃ j, f = (colChart S T w i).chain.face j

def ambient (v : Blade I → ℝ) (θ : ℝ) : Key I → SaddleShell.Placement :=
  Sum.elim (spatialL S T v θ) (localR T v)

theorem ambient_cont {X : Type} [TopologicalSpace X] {q : X → Blade I → ℝ} {f : X → ℝ}
    {p : X → Pt} (hp : Continuous p) (hq : Continuous q) (hf : Continuous f) (k : Key I) :
    Continuous fun x => (ambient S T (q x) (f x) k).f (p x) := by
  rcases k with i|i
  · exact spatialL_cont S T hp hq hf i
  exact localR_cont T hp hq i

variable {S T} {w : |δ| ≤ 3} {p : Pt}

theorem assigned_left {i : Option (A I)} (h : assigned S T w (.inl i) f)
    (m : p ∈ convexHull ℝ (vertices f)) (v : Blade I → ℝ) :
    Left S T w v f (SaddleKin.point p) (SaddleKin.point ((localL S v i).f p)) := by
  cases i with
  | none => exact .inl ⟨h,m,rfl⟩
  | some i =>
    obtain ⟨j,rfl⟩ := h
    obtain ⟨x,u,e⟩ := weights_of_hull m
    exact .inr ⟨i,j,rfl,⟨x,u,congrArg SaddleKin.point e⟩,rfl⟩

theorem assigned_right {i : Option (B I)} (h : assigned S T w (.inr i) f)
    (m : p ∈ convexHull ℝ (vertices f)) (v : Blade I → ℝ) :
    Right S T w v f (SaddleKin.point p) (SaddleKin.point ((localR T v i).f p)) := by
  cases i with
  | none => exact .inl ⟨h,m,rfl⟩
  | some i =>
    obtain ⟨j,rfl⟩ := h
    obtain ⟨x,u,e⟩ := weights_of_hull m
    exact .inr ⟨i,j,rfl,⟨x,u,congrArg SaddleKin.point e⟩,rfl⟩

#print axioms ambient_cont
#print axioms assigned_left
#print axioms assigned_right
end TriangleTree.Book.Clear
