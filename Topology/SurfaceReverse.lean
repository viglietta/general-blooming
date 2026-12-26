import SurfaceFlag

noncomputable section
namespace SurfaceExact
open scoped Classical

variable {V E F : Type}

abbrev Node (V E F : Type) := V ⊕ E ⊕ F

def Flag.has {ends : E → Finset V} {sides : E → Finset F}
    (a : Flag ends sides) (i : Node V E F) : Prop :=
  i = .inl a.x ∨ i = .inr (.inl a.e) ∨ i = .inr (.inr a.f)

def AllExact (ends : E → Finset V) (sides : E → Finset F) : Prop :=
  ∀ b : Node V E F → Node V E F → Bool,
    (∀ (a : Flag ends sides) i j k, a.has i → a.has j → a.has k →
      (b i j ^^ b j k) = b i k) →
    ∃ p : Node V E F → Bool, ∀ (a : Flag ends sides) i j, a.has i → a.has j →
      b i j = (p i ^^ p j)

structure AtlasCore [Fintype V] [Fintype E] [Fintype F]
    (ends : E → Finset V) (sides : E → Finset F) : Prop where
  ends2 : ∀ e, (ends e).card = 2
  sides2 : ∀ e, (sides e).card = 2
  around : ∀ x f, (corners ends sides x f).card = 0 ∨ (corners ends sides x f).card = 2
  connected : Connected ends Finset.univ
  dual : Connected sides Finset.univ
  links : Circular ends sides
  rims : Circular sides ends
  everyV : ∀ x, ∃ f, Incident ends sides x f
  everyF : ∀ f, ∃ x, Incident ends sides x f

end SurfaceExact
end
