import SolverTreePins

namespace TriangleTree.Growth
open Relation Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 180000

variable {ι α : Type}

namespace Patch
variable (P : Patch ι α) {i j : ι}

def two (i j : ι) := ∃ x y, x ≠ y ∧ x ∈ P.corners i ∩ P.corners j ∧
    y ∈ P.corners i ∩ P.corners j

theorem swap (h : P.two i j) : P.two j i := by
  obtain ⟨x,y,t,a,b⟩ := h
  exact ⟨x,y,t,⟨a.2,a.1⟩,b.2,b.1⟩

def Unbranched := ∀ i j k x y, x ≠ y → x ∈ P.corners i ∩ P.corners j →
    y ∈ P.corners i ∩ P.corners j → x ∈ P.corners k → y ∈ P.corners k →
    i ≠ j → k = i ∨ k = j

theorem earlier (h : P.Unbranched) (e : i ≠ j) (l : P.rank j ≤ P.rank i) (w : P.two i j) :
    P.step i j := by
  obtain ⟨x,y,d,a,b⟩ := w
  have z := P.drops_at e l
  have u := P.lift e l a.1 a.2
  have v := P.lift e l b.1 b.2
  have m := h i j _ x y d a b u.2.2 v.2.2 e
  exact ⟨z,m.resolve_left (fun t => (P.drops _ z).ne (congrArg P.rank t))⟩

theorem adjacency (h : P.Unbranched) : P.adj i j ↔ i ≠ j ∧ P.two i j := by
  constructor
  · rintro (⟨d,rfl⟩|⟨d,rfl⟩)
    · exact ⟨fun t => (P.drops i d).ne' (congrArg P.rank t),P.hinge i d⟩
    exact ⟨fun t => (P.drops j d).ne (congrArg P.rank t),P.swap (P.hinge j d)⟩
  rintro ⟨e,w⟩
  rcases le_total (P.rank j) (P.rank i) with l|l
  · exact .inl (P.earlier h e l w)
  exact .inr (P.earlier h e.symm l (P.swap w))

theorem tree [Fintype ι] (h : P.Unbranched) :
    let A := fun i j => i ≠ j ∧ P.two i j
    (∀ i j, ReflTransGen A i j) ∧
    (∀ f : ℕ → ι, (∀ i, A (f i) (f (i+1))) → ∃ i, f i = f (i+2)) := by
  have e : (fun i j => i ≠ j ∧ P.two i j) = P.adj :=
    funext fun _ => funext fun _ => propext (P.adjacency h).symm
  dsimp only
  rw [e]
  exact ⟨P.connected,fun f w => P.acyclic f (fun i => (P.adjacency h).mpr (w i))⟩

#print axioms tree
end Patch
end
end TriangleTree.Growth
