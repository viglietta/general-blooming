import SurfaceContour

noncomputable section
namespace SurfaceExact
open scoped Classical

variable {V E F : Type}

structure Pairing {A : Type} (R : A → A → Prop) where
  next : A → A
  ne : ∀ a, a ≠ next a
  pair : ∀ a, R a (next a)
  unique : ∀ a b, R a b → b = a ∨ b = next a
  back : ∀ a, next (next a) = a

def Pairing.make {A : Type} {R : A → A → Prop}
    (symm : ∀ x y, R x y → R y x)
    (h : ∀ x, ∃ y, x ≠ y ∧ R x y ∧ ∀ z, R x z → z = x ∨ z = y) : Pairing R := by
  let n := fun x => Classical.choose (h x)
  have q (x : A) : x ≠ n x ∧ R x (n x) ∧ ∀ z, R x z → z = x ∨ z = n x :=
    Classical.choose_spec (h x)
  refine ⟨n, fun x => (q x).1, fun x => (q x).2.1, fun x => (q x).2.2, ?_⟩
  intro x
  exact (((q (n x)).2.2 _ (symm _ _ (q x).2.1)).resolve_left (q x).1).symm

theorem mate {s : Finset V} (h : s.card = 2) {x : V} (hx : x ∈ s) :
    ∃ y ∈ s, x ≠ y ∧ ∀ z ∈ s, z = x ∨ z = y := by
  obtain ⟨a, b, ne, rfl⟩ := Finset.card_eq_two.mp h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨b, by simp, ne, fun z hz => by simpa using hz⟩
  · exact ⟨a, by simp, ne.symm, fun z hz => Or.symm (by simpa using hz : z = a ∨ z = x)⟩

instance Flag.fintype [Fintype V] [Fintype E] [Fintype F]
    {ends : E → Finset V} {sides : E → Finset F} : Fintype (Flag ends sides) :=
  Fintype.ofInjective (fun p => (p.x, p.e, p.f))
    (fun _ _ h => Flag.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1
      (Prod.mk.inj (Prod.mk.inj h).2).2)

namespace Atlas

variable [Fintype V] [Fintype E] [Fintype F]
    {ends : E → Finset V} {sides : E → Finset F} (H : Atlas ends sides)

def turn : Pairing (@Flag.corner V E F ends sides) := by
  apply Pairing.make (fun _ _ h => h.symm)
  rintro ⟨x, e, f, hx, hf⟩
  have he : e ∈ corners ends sides x f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hf⟩
  have two := (H.around x f).resolve_left (Nat.ne_of_gt (Finset.card_pos.mpr ⟨e, he⟩))
  obtain ⟨d, hd, ne, many⟩ := mate two he
  obtain ⟨xd, fd⟩ := (Finset.mem_filter.mp hd).2
  refine ⟨⟨x,d,f,xd,fd⟩, fun eq => ne (congrArg Flag.e eq), ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨y, k, g, hy, hg⟩ ⟨eqx, eqf⟩
  change x = y at eqx
  change f = g at eqf
  subst y g
  rcases many k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy, hg⟩) with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl

def cross (I : Finset E) : Pairing (@Flag.across V E F ends sides I) := by
  apply Pairing.make (fun _ _ h => h.symm)
  rintro ⟨x, e, f, hx, hf⟩
  by_cases pick : e ∈ I
  · obtain ⟨y, hy, ne, many⟩ := mate (H.ends2 e) hx
    refine ⟨⟨y,e,f,hy,hf⟩, fun eq => ne (congrArg Flag.x eq), ⟨rfl, .inl ⟨pick, rfl⟩⟩, ?_⟩
    rintro ⟨z, k, g, hz, hg⟩ ⟨eq, side⟩
    have fg : f = g := (side.resolve_right (fun h => h.1 pick)).2
    change e = k at eq
    subst g k
    rcases many z hz with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  obtain ⟨g, hg, ne, many⟩ := mate (H.sides2 e) hf
  refine ⟨⟨x,e,g,hx,hg⟩, fun eq => ne (congrArg Flag.f eq), ⟨rfl, .inr ⟨pick,rfl⟩⟩, ?_⟩
  rintro ⟨y, k, j, hy, hj⟩ ⟨eq, side⟩
  have xy : x = y := (side.resolve_left (fun h => pick h.1)).2
  change e = k at eq
  subst y k
  rcases many j hj with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl

end Atlas
end SurfaceExact
end
