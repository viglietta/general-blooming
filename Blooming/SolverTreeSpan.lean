import SolverSampleLayoutFaces

namespace TriangleTree.Growth
open Relation Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 180000

open Book.Clear.Order.Layout
open SaddleKin (Side)
open Balance.Zigzag
open Crossing
namespace Page
variable {d : Side} {n : ℕ} {i j : Tile d n} {x y : ℕ}

def vertices (i : Tile d n) : Set ℕ :=
  {(indices i).a,(indices i).b,(indices i).c}

def outer (i : Tile d n) (x y : ℕ) :=
  (indices i).a = min x y ∧ (indices i).c = max x y

theorem alternate (h : 0 < n) (a : x ∈ vertices i ∩ vertices j)
    (b : y ∈ vertices i ∩ vertices j) (e : x ≠ y)
    (r : Outside (indices i) (indices j)) :
    ¬ outer i x y ∧ outer j x y := by
  have f (t : ℕ) (m : t ∈ vertices i ∩ vertices j) :
      t = (indices j).a ∨ t = (indices j).c := by
    have u := valid h j
    unfold Span.Valid at u
    unfold Outside at r
    simp only [vertices,mem_inter_iff,mem_insert_iff,mem_singleton_iff] at m
    omega
  have c := f x a
  have s := f y b
  have p := valid h i
  have q := valid h j
  unfold Span.Valid at p q
  unfold Outside at r
  unfold outer
  constructor <;> omega

theorem opposite (h : 0 < n) (a : x ∈ vertices i ∩ vertices j)
    (b : y ∈ vertices i ∩ vertices j) (e : x ≠ y) (z : i ≠ j) :
    outer i x y ↔ ¬ outer j x y := by
  rcases Book.Clear.Order.Layout.separate i j with k|k|k
  · exact (z k).elim
  · obtain ⟨u,v⟩ := alternate h a b e k
    exact ⟨fun g => (u g).elim,fun g => (g v).elim⟩
  obtain ⟨u,v⟩ := alternate (i:=j) (j:=i) h ⟨a.2,a.1⟩ ⟨b.2,b.1⟩ e k
  exact ⟨fun _ => u,fun _ => v⟩

theorem at_most_two (h : 0 < n) (i j k : Tile d n) (x y : ℕ)
    (e : x ≠ y) (a : x ∈ vertices i ∩ vertices j)
    (b : y ∈ vertices i ∩ vertices j) (c : x ∈ vertices k)
    (s : y ∈ vertices k) (z : i ≠ j) : k = i ∨ k = j := by
  by_contra! ne
  have l := opposite h a b e z
  have v := opposite h ⟨c,a.1⟩ ⟨s,b.1⟩ e ne.1
  have w := opposite h ⟨c,a.2⟩ ⟨s,b.2⟩ e ne.2
  tauto

#print axioms at_most_two
end Page
end
end TriangleTree.Growth
