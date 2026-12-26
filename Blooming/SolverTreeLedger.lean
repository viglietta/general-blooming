import SolverTreeEdges

namespace TriangleTree.Growth
open Relation Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 180000

variable {ι α : Type}

structure Ledger (ι α : Type) extends Rooted ι where
  corners : ι → Set α
  tip : ι → α
  old : ∀ i, i ≠ root → ∀ x ∈ corners i, x ≠ tip i → x ∈ corners (parent i)
  hinge : ∀ i, i ≠ root → ∃ x y, x ≠ y ∧ x ∈ corners i ∩ corners (parent i) ∧
    y ∈ corners i ∩ corners (parent i)

namespace Ledger
variable (L : Ledger ι α)

abbrev Slot := {x // x ∈ L.corners L.root} ⊕ {i // i ≠ L.root}

def value : L.Slot → α := Sum.elim Subtype.val (fun i => L.tip i.val)

def source : L.Slot → ι := Sum.elim (fun _ => L.root) Subtype.val

theorem birth (i : ι) (x : α) (a : x ∈ L.corners i) :
    ∃ u : L.Slot, L.value u = x ∧
      (L.source u = i ∨ L.rank (L.source u) < L.rank i) := by
  by_cases h : i = L.root
  · subst i
    exact ⟨.inl ⟨x,a⟩,rfl,.inl rfl⟩
  by_cases e : x = L.tip i
  · exact ⟨.inr ⟨i,h⟩,e.symm,.inl rfl⟩
  obtain ⟨u,b,c⟩ := birth (L.parent i) x (L.old i h x a e)
  refine ⟨u,b,.inr (lt_of_le_of_lt ?_ (L.drops i h))⟩
  exact c.elim (fun g => le_of_eq (congrArg L.rank g)) le_of_lt
termination_by L.rank i
decreasing_by exact L.drops i h

theorem unique (q : Function.Injective L.value) (i : ι) (a : i ≠ L.root) (j : ι)
    (ne : j ≠ i) (r : L.rank j ≤ L.rank i) : L.tip i ∉ L.corners j := by
  intro p
  obtain ⟨u,b,c⟩ := L.birth j (L.tip i) p
  have t : u = .inr ⟨i,a⟩ := q b
  subst u
  exact c.elim (fun x => ne x.symm) (fun x => (not_lt_of_ge r) x)

def assemble (q : Function.Injective L.value) : Patch ι α where
  toRooted := L.toRooted
  corners := L.corners
  tip := L.tip
  old := L.old
  fresh := L.unique q
  hinge := L.hinge

#print axioms assemble
end Ledger
end
end TriangleTree.Growth
