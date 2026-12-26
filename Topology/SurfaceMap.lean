import SurfaceExact
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset

noncomputable section
namespace SurfaceExact
open scoped Classical

variable {V E F : Type}

def Twice (p : V → Prop) := ∃ a b, a ≠ b ∧ ∀ x, p x ↔ x = a ∨ x = b

def Incident (ends : E → Finset V) (sides : E → Finset F) (x : V) (f : F) :=
  ∃ e, x ∈ ends e ∧ f ∈ sides e

def Along (ends : E → Finset V) (sides : E → Finset F) (x : V) (f g : F) :=
  ∃ e, x ∈ ends e ∧ f ∈ sides e ∧ g ∈ sides e

def Circular (ends : E → Finset V) (sides : E → Finset F) :=
  ∀ x f g, Incident ends sides x f → Incident ends sides x g →
    Relation.ReflTransGen (Along ends sides x) f g

structure Atlas [Fintype V] [Fintype E] [Fintype F]
    (ends : E → Finset V) (sides : E → Finset F) : Prop extends Mesh ends sides where
  dual : Connected sides Finset.univ
  links : Circular ends sides
  rims : Circular sides ends
  everyV : ∀ x, ∃ f, Incident ends sides x f
  everyF : ∀ f, ∃ x, Incident ends sides x f

theorem Atlas.flip [Fintype V] [Fintype E] [Fintype F] {ends : E → Finset V}
    {sides : E → Finset F} (h : Atlas ends sides) : Atlas sides ends := by
  refine ⟨h.toMesh.transpose h.dual, h.connected, h.rims, h.links, ?_, ?_⟩
  · intro f
    obtain ⟨x, e, hx, hf⟩ := h.everyF f
    exact ⟨x, e, hf, hx⟩
  · intro x
    obtain ⟨f, e, hx, hf⟩ := h.everyV x
    exact ⟨f, e, hf, hx⟩

abbrev Edge (r : V → V → Prop) := {s : Finset V // ∃ x y, r x y ∧ s = {x, y}}

def ends (r : V → V → Prop) (e : Edge r) : Finset V := e.val

def sides [Fintype V] [Fintype F] (r : V → V → Prop) (u : F → V → Prop) (e : Edge r) : Finset F :=
  Finset.univ.filter (fun f => ∀ x ∈ e.val, u f x)

def Link (r : V → V → Prop) (u : F → V → Prop) (x : V) (f g : F) :=
  ∃ y, r x y ∧ u f x ∧ u f y ∧ u g x ∧ u g y

structure PolyMap [Fintype V] [Fintype F] (r : V → V → Prop) (u : F → V → Prop) : Prop where
  simple : ∀ x, ¬r x x
  both : ∀ x y, r x y → r y x
  closed : ∀ x y, r x y → Twice fun f => u f x ∧ u f y
  twoSides : ∀ x f, u f x → Twice fun y => r x y ∧ u f y
  everyV : ∀ x, ∃ f, u f x
  everyF : ∀ f, ∃ x, u f x
  links : ∀ x f g, u f x → u g x → Relation.ReflTransGen (Link r u x) f g
  rims : ∀ f x y, u f x → u f y → Relation.ReflTransGen (fun a b => r a b ∧ u f a ∧ u f b) x y
  connected : ∀ x y, Relation.ReflTransGen r x y

theorem edge_other {x y z : V} (ne : x ≠ y) (e : ({x,y} : Finset V) = {x,z}) : y = z := by
  have m : y ∈ ({x,z} : Finset V) := by rw [← e]; simp
  exact Finset.mem_singleton.mp ((Finset.mem_insert.mp m).resolve_left ne.symm)

variable {r : V → V → Prop} {u : F → V → Prop}

def edge {x y : V} (h : r x y) : Edge r := ⟨{x,y}, x, y, h, rfl⟩

theorem ends_edge {x y : V} (h : r x y) : ends r (edge h) = {x,y} := rfl

theorem sides_edge [Fintype V] [Fintype F] {x y : V} (h : r x y) (f : F) :
    f ∈ sides r u (edge h) ↔ u f x ∧ u f y := by
  rw [sides, Finset.mem_filter]
  simp only [edge, Finset.mem_univ, true_and]
  constructor
  · intro k
    exact ⟨k x (by simp), k y (by simp)⟩
  rintro ⟨a, b⟩ z hz
  rcases Finset.mem_insert.mp hz with eq | m
  · exact eq.symm ▸ a
  · exact (Finset.mem_singleton.mp m).symm ▸ b

namespace PolyMap
variable [Fintype V] [Fintype F] (h : PolyMap r u)
include h

theorem ne {x y : V} (a : r x y) : x ≠ y := by
  intro e
  exact h.simple y (e ▸ a)

theorem edge_at (e : Edge r) {x : V} (hx : x ∈ ends r e) :
    ∃ y, ∃ a : r x y, e = edge a := by
  obtain ⟨s, a, b, hab, rfl⟩ := e
  change x ∈ ({a,b} : Finset V) at hx
  rcases Finset.mem_insert.mp hx with rfl | m
  · exact ⟨b, hab, rfl⟩
  obtain rfl := Finset.mem_singleton.mp m
  exact ⟨a, h.both _ _ hab, Subtype.ext (Finset.pair_comm _ _)⟩

theorem ends2 (e : Edge r) : (ends r e).card = 2 := by
  obtain ⟨s, x, y, a, rfl⟩ := e
  exact Finset.card_pair (h.ne a)

theorem sides2 (e : Edge r) : (sides r u e).card = 2 := by
  obtain ⟨s, x, y, a, rfl⟩ := e
  obtain ⟨f, g, ne, all⟩ := h.closed x y a
  refine Finset.card_eq_two.mpr ⟨f, g, ne, ?_⟩
  ext k
  change k ∈ sides r u (edge a) ↔ _
  rw [sides_edge, Finset.mem_insert, Finset.mem_singleton]
  exact all k

theorem incident (x : V) (f : F) : Incident (ends r) (sides r u) x f ↔ u f x := by
  constructor
  · rintro ⟨e, hx, hf⟩
    rw [sides, Finset.mem_filter] at hf
    exact hf.2 x hx
  intro ux
  obtain ⟨a, b, _, hall⟩ := h.twoSides x f ux
  have z := (hall a).mpr (.inl rfl)
  exact ⟨edge z.1, by simp [ends_edge], (sides_edge _ _).mpr ⟨ux, z.2⟩⟩

theorem around (x : V) (f : F) :
    (corners (ends r) (sides r u) x f).card = 0 ∨
    (corners (ends r) (sides r u) x f).card = 2 := by
  by_cases ux : u f x
  · obtain ⟨a, b, ne, hall⟩ := h.twoSides x f ux
    have va := (hall a).mpr (.inl rfl)
    have vb := (hall b).mpr (.inr rfl)
    have diff : edge va.1 ≠ edge vb.1 := fun eq => ne (edge_other (h.ne va.1) (congrArg Subtype.val eq))
    refine Or.inr (Finset.card_eq_two.mpr ⟨_, _, diff, ?_⟩)
    ext e
    simp only [corners, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hf⟩
      obtain ⟨y, hy, rfl⟩ := h.edge_at e hx
      have uy := ((sides_edge hy f).mp hf).2
      rcases (hall y).mp ⟨hy, uy⟩ with eq | eq
      · exact .inl (Subtype.ext (congrArg (fun z => ({x,z} : Finset V)) eq))
      · exact .inr (Subtype.ext (congrArg (fun z => ({x,z} : Finset V)) eq))
    rintro (rfl | rfl)
    · exact ⟨by simp [ends_edge], (sides_edge _ _).mpr ⟨ux, va.2⟩⟩
    · exact ⟨by simp [ends_edge], (sides_edge _ _).mpr ⟨ux, vb.2⟩⟩
  left
  refine Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem ?_)
  intro e he
  exact ux ((h.incident x f).mp ⟨e, (Finset.mem_filter.mp he).2⟩)

theorem oriented_count :
    Fintype.card {p : V × V // r p.1 p.2} = Fintype.card (Edge r) * 2 := by
  let T := {p : V × V // r p.1 p.2}
  let W := Σ e : Edge r, ↥(ends r e)
  let m : T → W := fun a => ⟨edge a.2, a.1.1, by simp [ends_edge]⟩
  have bij : Function.Bijective m := by
    constructor
    · rintro ⟨⟨x, y⟩, a⟩ ⟨⟨z, w⟩, b⟩ eq
      have e : ({x,y} : Finset V) = {z,w} := congrArg (fun k : W => k.1.val) eq
      have xz : x = z := congrArg (fun k : W => k.2.val) eq
      subst z
      exact Subtype.ext (Prod.ext rfl (edge_other (h.ne a) e))
    · rintro ⟨e, x, hx⟩
      obtain ⟨y, hy, rfl⟩ := h.edge_at e hx
      exact ⟨⟨(x,y), hy⟩, rfl⟩
  rw [Fintype.card_of_bijective bij]
  change Fintype.card (Σ e : Edge r, ↥(ends r e)) = _
  simp only [Fintype.card_sigma, Fintype.card_coe, h.ends2, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]

end PolyMap
end SurfaceExact
end
