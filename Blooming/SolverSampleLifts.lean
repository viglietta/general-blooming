import SolverSampleStatic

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

def Plate {m : ℕ} (C : Balance.Chain m) (d : Side) (r : ℝ) (q : V) (f : Face) :=
  (∃ j, vertices f = vertices (page C d r j)) ∨ vertices f = crown C d r q

theorem Plate.subset {m : ℕ} {C : Balance.Chain m} {d : Side} {q : V} {f : Face}
    (h : Plate C d r q f) :
    vertices f ⊆ insert (coords q) (stations C d r) := by
  rcases h with ⟨j,e⟩|e
  · rw [e]
    exact fun _ w => .inr (page_stations _ d j w)
  rw [e]
  exact hub_stations _ d _

section
variable (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))
    (w : |δ| ≤ 3) (v : Blade I → ℝ) (f : Face) (P X : V)

def Left :=
  (Plate (leftChain (K:=I) S) .left r (footR I T) f ∧
    coords P ∈ convexHull ℝ (vertices f) ∧ X = P) ∨
  (∃ i j, f = (rowChart S T w i).chain.face j ∧ Triangle (rowChart S T w i) j P ∧
    X = leftAt S i (v (.inl i)) P)

def Right :=
  (Plate (rightChain (K:=I) T) .right r (footL I S) f ∧
    coords P ∈ convexHull ℝ (vertices f) ∧ X = P) ∨
  (∃ i j, f = (colChart S T w i).chain.face j ∧ Triangle (colChart S T w i) j P ∧
    X = rightAt T i (v (.inr i)) P)
end

variable {w : |δ| ≤ 3} {f g : Face} {X : V}

theorem Left.casesOn (h : Left S T w v f P X) :
    (coords P ∈ convexHull ℝ (vertices f) ∧ vertices f ⊆ leftPins S T ∧ X = P) ∨
      (∃ i j, f = (rowChart S T w i).chain.face j ∧ Triangle (rowChart S T w i) j P ∧
        X = leftAt S i (v (.inl i)) P) := by
  rcases h with ⟨u,a,b⟩|t
  · exact .inl ⟨a,u.subset,b⟩
  exact .inr t

theorem Right.casesOn (h : Right S T w v f P X) :
    (coords P ∈ convexHull ℝ (vertices f) ∧ vertices f ⊆ rightPins S T ∧ X = P) ∨
      (∃ i j, f = (colChart S T w i).chain.face j ∧ Triangle (colChart S T w i) j P ∧
        X = rightAt T i (v (.inr i)) P) := by
  rcases h with ⟨u,a,b⟩|t
  · exact .inl ⟨a,u.subset,b⟩
  exact .inr t

def Shared (f g : Face) (P Q : V) :=
  P = Q ∧ coords P ∈ convexHull ℝ (vertices f ∩ vertices g)

theorem Shared.symm (e : Shared f g P Q) : Shared g f Q P :=
  ⟨e.1.symm,by rw [Set.inter_comm,← e.1]; exact e.2⟩

#print axioms Left.casesOn
#print axioms Right.casesOn
end TriangleTree.Book.Clear
