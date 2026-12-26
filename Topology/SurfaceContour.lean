import SurfaceFlag

noncomputable section
namespace SurfaceExact
open scoped Classical

variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F]
    {ends : E → Finset V} {sides : E → Finset F}
    {S : Finset V} {I : Finset E}

structure Stable (ends : E → Finset V) (sides : E → Finset F)
    (I : Finset E) (p : V → F → Prop) : Prop where
  along : ∀ e ∈ I, ∀ x ∈ ends e, ∀ y ∈ ends e, ∀ f ∈ sides e, p x f ↔ p y f
  around : ∀ e ∉ I, ∀ x ∈ ends e, ∀ f ∈ sides e, ∀ g ∈ sides e, p x f ↔ p x g

namespace Atlas
variable (H : Atlas ends sides) {p : V → F → Prop}
include H

theorem restore {x y : V} {e : E} (g : Grown ends S I) (hy : y ∉ S)
    (edge : ends e = {x,y}) (c : Stable ends sides (insert e I) p) :
    Stable ends sides I p := by
  have iy (k : E) (yk : y ∈ ends k) : k ∉ I := fun hk => hy (g.covered hk yk)
  have none : ¬Crosses (sides e) {f | p y f} := by
    intro cross
    have ye : y ∈ ends e := by rw [edge]; simp
    apply H.flip.toMesh.no_single _ y e ye cross
    rintro k yk ⟨a, ak, b, bk, ha, hb⟩
    by_contra ne
    have out : k ∉ insert e I := fun h =>
      (Finset.mem_insert.mp h).elim ne (iy k yk)
    exact hb ((c.around _ out _ yk _ ak _ bk).mp ha)
  have eq (a b : F) (ae : a ∈ sides e) (be : b ∈ sides e) : p y a ↔ p y b := by
    constructor
    · intro u
      by_contra v
      exact none ⟨a, ae, b, be, u, v⟩
    · intro u
      by_contra v
      exact none ⟨b, be, a, ae, u, v⟩
  refine ⟨fun k hk => c.along k (Finset.mem_insert_of_mem hk), ?_⟩
  intro k hk a ak f fk l lk
  by_cases ne : k = e
  · subst k
    have ye : y ∈ ends e := by rw [edge]; simp
    have z := c.along e (Finset.mem_insert_self _ _) a ak y ye
    exact (z f fk).trans ((eq f l fk lk).trans (z l lk).symm)
  exact c.around k (fun h => (Finset.mem_insert.mp h).elim ne hk) a ak f fk l lk

theorem flat (g : Grown ends S I) (c : Stable ends sides I p) : Stable ends sides ∅ p := by
  induction g with
  | start => exact c
  | attach prev _ hy _ edge ih => exact ih (H.restore prev hy edge c)

theorem vertex_uniform (g : Grown ends S I) (c : Stable ends sides I p)
    {x : V} {a b : F} (ha : Incident ends sides x a) (hb : Incident ends sides x b) :
    p x a ↔ p x b := by
  have l := H.links x a b ha hb
  clear hb
  induction l with
  | refl => exact Iff.rfl
  | tail _ step ih =>
    obtain ⟨e, he, a, b⟩ := step
    exact ih.trans ((H.flat g c).around e (Finset.notMem_empty _) _ he _ a _ b)

theorem uniform (g : Grown ends S I) (c : Stable ends sides I p)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S)
    {a b : F} (ha : Incident ends sides x a) (hb : Incident ends sides y b) :
    p x a → p y b := by
  intro pa
  let A := {v | ∀ f, Incident ends sides v f → p v f}
  have left : x ∈ A := fun _ hf => (H.vertex_uniform g c ha hf).mp pa
  by_contra pn
  have right : y ∉ A := fun k => pn (k _ hb)
  obtain ⟨e, he, r, re, t, te, u, v⟩ := g.crossing A hx hy left right
  obtain ⟨f, fe⟩ := Finset.card_pos.mp (show 0 < (sides e).card by rw [H.sides2]; decide)
  have at_t := (c.along e he _ re _ te _ fe).mp (u _ ⟨e, re, fe⟩)
  exact v (fun _ kt => (H.vertex_uniform g c ⟨e, te, fe⟩ kt).mp at_t)

theorem contour (g : Grown ends S I) (C : Flag ends sides → Prop)
    (fix : ∀ a b, Flag.step I a b → (C a ↔ C b))
    {a b : Flag ends sides} (ha : a.x ∈ S) (hb : b.x ∈ S) : C a → C b := by
  let q (x : V) (f : F) := ∃ c : Flag ends sides, x = c.x ∧ f = c.f ∧ C c
  have test (c : Flag ends sides) : q c.x c.f ↔ C c := by
    constructor
    · rintro ⟨d, x, f, cd⟩
      exact (fix c d (.inl ⟨x, f⟩)).mpr cd
    exact fun cc => ⟨c, rfl, rfl, cc⟩
  have stable : Stable ends sides I q := by
    constructor
    · intro e mem x hx y hy f hf
      let l : Flag ends sides := ⟨x, e, f, hx, hf⟩
      let r : Flag ends sides := ⟨y, e, f, hy, hf⟩
      exact (test l).trans ((fix l r (.inr ⟨rfl, .inl ⟨mem, rfl⟩⟩)).trans (test r).symm)
    · intro e out x hx f hf j hj
      let l : Flag ends sides := ⟨x, e, f, hx, hf⟩
      let r : Flag ends sides := ⟨x, e, j, hx, hj⟩
      exact (test l).trans ((fix l r (.inr ⟨rfl, .inr ⟨out, rfl⟩⟩)).trans (test r).symm)
  intro ca
  exact (test b).mp (H.uniform g stable ha hb ⟨a.e, a.hx, a.hf⟩
    ⟨b.e, b.hx, b.hf⟩ ((test a).mpr ca))

end Atlas
end SurfaceExact
end
