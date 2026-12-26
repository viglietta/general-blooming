import SurfaceAtlas

noncomputable section
namespace SurfaceExact
open scoped Classical

variable {V E F : Type}

@[ext] structure Flag (ends : E → Finset V) (sides : E → Finset F) where
  x : V
  e : E
  f : F
  hx : x ∈ ends e
  hf : f ∈ sides e

namespace Flag
variable {ends : E → Finset V} {sides : E → Finset F}
abbrev Pair (ends : E → Finset V) (sides : E → Finset F) :=
  Flag ends sides × Flag ends sides

def corner (a b : Flag ends sides) := a.x = b.x ∧ a.f = b.f

def across (I : Finset E) (a b : Flag ends sides) :=
  a.e = b.e ∧ ((a.e ∈ I ∧ a.f = b.f) ∨ (a.e ∉ I ∧ a.x = b.x))

def step (I : Finset E) (a b : Flag ends sides) := corner a b ∨ across I a b

def chain (I : Finset E) (p q : Pair ends sides) :=
  p.2 ≠ q.1 ∧ across I p.2 q.1

def vertices (l : List (Pair ends sides)) : List (Flag ends sides) :=
  l.flatMap (fun p => [p.1, p.2])

structure Tour (S : Finset V) (I : Finset E) (a b : Flag ends sides)
    (l : List (Pair ends sides)) : Prop where
  first : (vertices l).head? = some a
  last : (vertices l).getLast? = some b
  corners : ∀ p ∈ l, corner p.1 p.2
  edges : l.IsChain (chain I)
  nodup : (vertices l).Nodup
  cover : ∀ p, p ∈ vertices l ↔ p.x ∈ S

def swap (a : Flag ends sides) : Flag sides ends :=
  ⟨a.f, a.e, a.x, a.hf, a.hx⟩

theorem corner.symm {a b : Flag ends sides} (h : corner a b) : corner b a :=
  ⟨h.1.symm, h.2.symm⟩

theorem across.symm {a b : Flag ends sides} {I : Finset E} (h : across I a b) : across I b a := by
  refine ⟨h.1.symm, ?_⟩
  rw [← h.1]
  exact h.2.imp (fun z => ⟨z.1, z.2.symm⟩) (fun z => ⟨z.1, z.2.symm⟩)

end Flag
end SurfaceExact
end
