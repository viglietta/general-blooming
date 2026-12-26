import SolverTreeTriples

namespace TriangleTree.Growth
open Relation Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 180000

variable {ι α : Type}

structure Frame (T : Rooted ι) (s : ι → Set α) : Prop where
  three : ∀ i, triangle (s i)
  uses : ∀ x, ∃ i, x ∈ s i
  shared : ∀ i j, T.step i j → edge (s i) (s j)

namespace Frame
variable {T : Rooted ι} {s : ι → Set α} (h : Frame T s)
include h

theorem available (i : ι) :
    ∃ z, i ≠ T.root → ∀ x ∈ s i, x ≠ z → x ∈ s (T.parent i) := by
  by_cases t : i = T.root
  · obtain ⟨x,_⟩ := h.three i
    exact ⟨x,fun e => (e t).elim⟩
  obtain ⟨z,a⟩ := (h.three i).spare (h.shared i _ ⟨t,rfl⟩)
  exact ⟨z,fun _ => a⟩

def ledger : Ledger ι α where
  toRooted := T
  corners := s
  tip i := (h.available i).choose
  old i := (h.available i).choose_spec
  hinge i e := h.shared i _ ⟨e,rfl⟩

variable [Fintype ι] [Fintype α]

theorem at_most : Fintype.card α ≤ Fintype.card ι + 2 :=
  (h.ledger.exact_count (h.three T.root).size h.uses).1

def patch (m : Fintype.card ι + 2 ≤ Fintype.card α) : Patch ι α :=
  h.ledger.automatic (h.three T.root).size h.uses m

theorem pins (m : Fintype.card ι + 2 ≤ Fintype.card α)
    {x : α} {i j : ι} (a : x ∈ s i) (b : x ∈ s j) :
    ReflTransGen (fun i j => T.adj i j ∧ x ∈ s i ∩ s j) i j :=
  (h.patch m).linked i j a b

#print axioms patch
#print axioms pins
end Frame
end
end TriangleTree.Growth
