import SurfaceExactBase

namespace SurfaceExact
open scoped Classical

variable {V E : Type} {ends : E → Finset V} {D : Finset E}

inductive Grown (ends : E → Finset V) : Finset V → Finset E → Prop where
  | start (x : V) : Grown ends {x} ∅
  | attach {S : Finset V} {D : Finset E} {x y : V} {e : E} :
      Grown ends S D → x ∈ S → y ∉ S → e ∉ D → ends e = {x,y} →
      Grown ends (insert y S) (insert e D)

theorem Connected.walk (h : Connected ends D) (x y : V) :
    Relation.ReflTransGen (Adj ends D) x y := by
  let A := {v | Relation.ReflTransGen (Adj ends D) x v}
  by_contra hn
  obtain ⟨e, he, a, ha, b, hb, u, v⟩ := h A ⟨x, .refl⟩ ⟨y, hn⟩
  have ne : a ≠ b := by intro eq; exact v (eq ▸ u)
  exact v (Relation.ReflTransGen.tail u ⟨ne, e, he, ha, hb⟩)

theorem connected_of_walk (h : ∀ x y : V, Relation.ReflTransGen (Adj ends D) x y) :
    Connected ends D := by
  rintro A ⟨x, hx⟩ ⟨y, hy⟩
  by_contra bad
  apply hy
  clear hy
  induction h x y with
  | refl => exact hx
  | @tail a b _ hab ih =>
    by_contra hn
    obtain ⟨_, e, he, ha, hb⟩ := hab
    exact bad ⟨e, he, a, ha, b, hb, ih, hn⟩

theorem pair_of_mem {s : Finset V} (h : s.card = 2) {x y : V}
    (hx : x ∈ s) (hy : y ∈ s) (e : x ≠ y) : s = {x,y} := by
  symm
  apply Finset.eq_of_subset_of_card_le _ (by rw [h, Finset.card_pair e])
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl | h'
  · exact hx
  · rwa [Finset.mem_singleton.mp h']

namespace Grown

variable {S : Finset V} (g : Grown ends S D)
include g

theorem count : D.card + 1 = S.card := by
  induction g with
  | start x => simp
  | attach _ _ yn en _ ih => rw [Finset.card_insert_of_notMem en, Finset.card_insert_of_notMem yn, ih]

theorem covered {e : E} (he : e ∈ D) : ends e ⊆ S := by
  induction g with
  | start x => contradiction
  | @attach S D x y f prev hx _ _ eq ih =>
    rcases Finset.mem_insert.mp he with rfl | inD
    · rw [eq]
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | h
      · exact Finset.mem_insert_of_mem hx
      · rw [Finset.mem_singleton.mp h]
        exact Finset.mem_insert_self _ _
    · exact fun _ h => Finset.mem_insert_of_mem (ih inD h)

theorem crossing (A : Set V) {a b : V} (ha : a ∈ S) (hb : b ∈ S) (u : a ∈ A) (v : b ∉ A) :
    ∃ e ∈ D, Crosses (ends e) A := by
  induction g generalizing a b with
  | start x =>
    rw [Finset.mem_singleton.mp ha] at u
    rw [Finset.mem_singleton.mp hb] at v
    exact False.elim (v u)
  | @attach S D x y e prev hx yn en eq ih =>
    have edge : x ∈ ends e ∧ y ∈ ends e := by rw [eq]; simp
    by_cases m : x ∈ A ↔ y ∈ A
    · have left : ∃ z ∈ S, z ∈ A := by
        rcases Finset.mem_insert.mp ha with rfl | h
        · exact ⟨x, hx, m.mpr u⟩
        · exact ⟨a, h, u⟩
      have right : ∃ z ∈ S, z ∉ A := by
        rcases Finset.mem_insert.mp hb with rfl | h
        · exact ⟨x, hx, fun k => v (m.mp k)⟩
        · exact ⟨b, h, v⟩
      obtain ⟨l, hl, il⟩ := left
      obtain ⟨r, hr, ir⟩ := right
      obtain ⟨f, hf, c⟩ := ih hl hr il ir
      exact ⟨f, Finset.mem_insert_of_mem hf, c⟩
    refine ⟨e, Finset.mem_insert_self _ _, ?_⟩
    by_cases p : x ∈ A
    · exact ⟨x, edge.1, y, edge.2, p, fun q => m (iff_of_true p q)⟩
    · exact ⟨y, edge.2, x, edge.1, Classical.byContradiction fun q => m (iff_of_false p q), p⟩

theorem leaf {J : Finset E} (sub : J ⊆ D) (ne : J.Nonempty) :
    ∃ y e, e ∈ J ∧ y ∈ ends e ∧ ∀ f ∈ J, y ∈ ends f → f = e := by
  induction g with
  | start x =>
    obtain ⟨e, he⟩ := ne
    exact False.elim (Finset.notMem_empty e (sub he))
  | @attach S D x y e prev hx yn en eq ih =>
    by_cases h : e ∈ J
    · refine ⟨y, e, h, by rw [eq]; simp, ?_⟩
      intro f hf yf
      rcases Finset.mem_insert.mp (sub hf) with eq' | mem
      · exact eq'
      · exact False.elim (yn (prev.covered mem yf))
    · apply ih
      intro f hf
      exact (Finset.mem_insert.mp (sub hf)).resolve_left (fun eq => h (eq ▸ hf))

end Grown

variable [Fintype V]

theorem Grown.tree (h : Grown ends Finset.univ D) : Tree ends D := by
  refine ⟨?_, by rw [h.count, Finset.card_univ]⟩
  rintro A ⟨x, hx⟩ ⟨y, hy⟩
  exact h.crossing A (Finset.mem_univ x) (Finset.mem_univ y) hx hy

theorem Connected.extend (h : Connected ends D) (two : ∀ e, (ends e).card = 2)
    {S : Finset V} {I : Finset E} (g : Grown ends S I) (sub : I ⊆ D) :
    ∃ J ⊆ D, Grown ends Finset.univ J := by
  suffices ∀ n : ℕ, ∀ S : Finset V, ∀ I : Finset E, Grown ends S I → I ⊆ D →
      Fintype.card V ≤ S.card + n → ∃ J ⊆ D, Grown ends Finset.univ J from
    this (Fintype.card V) S I g sub (by omega)
  intro n
  induction n with
  | zero =>
    intro S I g sub b
    have eq := Finset.eq_univ_of_card S (Nat.le_antisymm S.card_le_univ b)
    exact ⟨I, sub, eq ▸ g⟩
  | succ n ih =>
    intro S I g sub b
    by_cases full : S = Finset.univ
    · exact ⟨I, sub, full ▸ g⟩
    have out : (↑S : Set V)ᶜ.Nonempty := by
      by_contra hn
      apply full
      ext v
      simp only [Finset.mem_univ, iff_true]
      exact Classical.byContradiction (fun e => hn ⟨v, e⟩)
    have inp : S.Nonempty := Finset.card_pos.mp (by have := g.count; omega)
    obtain ⟨e, he, x, xe, y, ye, xs, ys⟩ := h S inp out
    have xy : x ≠ y := fun eq => ys (eq ▸ xs)
    have en : e ∉ I := fun mem => ys (g.covered mem ye)
    have more := g.attach (x := x) (y := y) xs ys en (pair_of_mem (two e) xe ye xy)
    apply ih _ _ more
    · exact Finset.insert_subset he sub
    rw [Finset.card_insert_of_notMem (show y ∉ S from ys)]
    omega

theorem Connected.spanning (h : Connected ends D) (two : ∀ e, (ends e).card = 2)
    [Nonempty V] : ∃ J ⊆ D, Grown ends Finset.univ J :=
  h.extend two (.start (Classical.arbitrary V)) (Finset.empty_subset _)

theorem Tree.grown (h : Tree ends D) (two : ∀ e, (ends e).card = 2) :
    Grown ends Finset.univ D := by
  have card := h.2
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨J, sub, g⟩ := h.1.spanning two
  have eq := g.count
  rw [Finset.card_univ] at eq
  have j := Finset.eq_of_subset_of_card_le sub (by omega)
  exact j ▸ g

end SurfaceExact
