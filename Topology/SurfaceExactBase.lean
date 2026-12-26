import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Relation

namespace SurfaceExact
open scoped Classical

variable {V E F : Type}

def Crosses (s : Finset V) (A : Set V) : Prop :=
  ∃ x ∈ s, ∃ y ∈ s, x ∈ A ∧ y ∉ A

def Connected (ends : E → Finset V) (D : Finset E) : Prop :=
  ∀ A : Set V, A.Nonempty → Aᶜ.Nonempty → ∃ e ∈ D, Crosses (ends e) A

def Tree [Fintype V] (ends : E → Finset V) (D : Finset E) : Prop :=
  Connected ends D ∧ D.card + 1 = Fintype.card V

def Adj (ends : E → Finset V) (D : Finset E) (x y : V) : Prop :=
  x ≠ y ∧ ∃ e ∈ D, x ∈ ends e ∧ y ∈ ends e

noncomputable def corners [Fintype E] (ends : E → Finset V) (sides : E → Finset F) (x : V) (f : F) :=
  Finset.univ.filter (fun e => x ∈ ends e ∧ f ∈ sides e)

structure Mesh [Fintype V] [Fintype E] [Fintype F]
    (ends : E → Finset V) (sides : E → Finset F) : Prop where
  ends2 : ∀ e, (ends e).card = 2
  sides2 : ∀ e, (sides e).card = 2
  around : ∀ x f, (corners ends sides x f).card = 0 ∨ (corners ends sides x f).card = 2
  connected : Connected ends Finset.univ
  euler : Fintype.card V + Fintype.card F = Fintype.card E + 2

end SurfaceExact
