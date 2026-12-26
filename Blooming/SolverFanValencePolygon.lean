import SolverFanValenceCut

noncomputable section
namespace TriangleTree.Growth.Valence
open Set
open scoped Classical
set_option maxHeartbeats 325000
set_option maxRecDepth 4096
variable {α β κ ι : Type}

open Book.Jacket Book.Jacket.Casing Book.Clear.Order.Layout
open Blade.Joint (Corner)
open Fill (hubs rays)
variable {n : ℕ}

def polygon (D : Fill.Mesh ι n) : ι ⊕ Fin (n+1) → Set (Fin (n+1))
  | .inl i => range (node D i)
  | .inr j => range (endpoint j)

theorem both {γ : Type} {f : Bool → γ} {x y : γ} (h : x ≠ y)
    (a : x ∈ range f) (b : y ∈ range f) :
    (x = f false ∧ y = f true) ∨ (x = f true ∧ y = f false) := by
  obtain ⟨(_|_),rfl⟩ := a <;> obtain ⟨(_|_),rfl⟩ := b <;>
    first | exact (h rfl).elim | exact .inl ⟨rfl,rfl⟩ | exact .inr ⟨rfl,rfl⟩

theorem distinct_port (a : 2 ≤ n) (i : Fin (n+1)) : i+1+1 ≠ i := by
  intro e
  have q (j : Fin (n+1)) : j = Fin.last n ↔ j.val = n := Fin.ext_iff
  have x := congrArg Fin.val e
  simp only [Fin.val_add_one,q] at x
  split_ifs at x <;> omega

theorem single_border {x y : Fin (n+1)} {D : Fill.Mesh ι n}
    (a : 2 ≤ n) (h : x ≠ y) (i j : Fin (n+1))
    (p : hits (polygon D) x y (.inr i)) (q : hits (polygon D) x y (.inr j)) : i = j := by
  have u : (x = i ∧ y = i+1) ∨ (x = i+1 ∧ y = i) :=
    both (f:=endpoint i) h p.1 p.2
  have v : (x = j ∧ y = j+1) ∨ (x = j+1 ∧ y = j) :=
    both (f:=endpoint j) h q.1 q.2
  have t := distinct_port a i
  have r := distinct_port a j
  grind

theorem clean_polygon {D : Fill.Mesh ι n}
    (a : 2 ≤ n) (one : Clean (fun i => range (node D i)))
    (e : ∀ i j k, endpoint k false ∈ range (node D i) → endpoint k true ∈ range (node D i) →
      endpoint k false ∈ range (node D j) → endpoint k true ∈ range (node D j) → i = j) :
    Clean (polygon D) := by
  intro x y h
  have g (k : Fin (n+1)) (q : hits (polygon D) x y (.inr k))
      (i j : ι) (p : hits (polygon D) x y (.inl i)) (r : hits (polygon D) x y (.inl j)) :
      (Sum.inl i : ι ⊕ Fin (n+1)) = .inl j := by
    apply congrArg Sum.inl
    rcases both (f:=endpoint k) h q.1 q.2 with ⟨u,v⟩|⟨u,v⟩ <;> subst x <;> subst y
    · exact e i j k p.1 p.2 r.1 r.2
    exact e i j k p.2 p.1 r.2 r.1
  have l (i j : Fin (n+1)) (p : hits (polygon D) x y (.inr i))
      (q : hits (polygon D) x y (.inr j)) :
      (Sum.inr i : ι ⊕ Fin (n+1)) = .inr j := congrArg Sum.inr (single_border a h i j p q)
  rintro (i|i) (j|j) (k|k) p q r
  · exact (one x y h i j k p q r).imp (congrArg Sum.inl)
      (Or.imp (congrArg Sum.inl) (congrArg Sum.inl))
  · exact .inl (g k r i j p q)
  · exact .inr (.inl (g j q k i r p))
  · exact .inr (.inr (l k j r q))
  · exact .inr (.inr (g i p k j r q))
  · exact .inr (.inl (l k i r p))
  · exact .inl (l i j p q)
  exact .inl (l i j p q)

#print axioms clean_polygon
end TriangleTree.Growth.Valence
