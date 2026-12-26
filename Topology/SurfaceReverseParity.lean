import SurfaceReverseCount

noncomputable section
namespace SurfaceExact.AtlasCore
open scoped Classical

variable {V E F : Type}
variable {ends : E → Finset V} {sides : E → Finset F}

private theorem mod_sum {A : Type} {q r : A → ℕ} (s : Finset A)
    (h : ∀ i ∈ s, q i % 2 = r i % 2) :
    (∑ i ∈ s, q i) % 2 = (∑ i ∈ s, r i) % 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s out ih =>
    rw [Finset.sum_insert out, Finset.sum_insert out, Nat.add_mod, Nat.add_mod (r a),
      h a (Finset.mem_insert_self _ _), ih (fun i hi => h _ (Finset.mem_insert_of_mem hi))]

variable [Fintype V] [Fintype E] [Fintype F] (h : AtlasCore ends sides)
include h

theorem parity {q r : V × F → ℕ} (e : E)
    (agree : ∀ k, k ≠ e → row ends sides q k % 2 = row ends sides r k % 2) :
    row ends sides q e % 2 = row ends sides r e % 2 := by
  have s := mod_sum (Finset.univ.erase e)
    (fun k hk => agree k (Finset.mem_erase.mp hk).1)
  have a := h.even q
  have b := h.even r
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e), Nat.add_mod] at a b
  rw [s] at a
  omega

theorem no_single (A : Set V) (f : F) (e : E)
    (hf : f ∈ sides e) (cross : Crosses (ends e) A)
    (single : ∀ k, f ∈ sides k → Crosses (ends k) A → k = e) : False := by
  let q : V × F → ℕ := fun p => if p.1 ∈ A ∧ p.2 = f then 1 else 0
  have formula (k : E) (fk : f ∈ sides k) {x y : V} (xy : x ≠ y) (eq : ends k = {x,y}) :
      row ends sides q k = (if x ∈ A then 1 else 0) + (if y ∈ A then 1 else 0) := by
    have sum (v : V) : (∑ g ∈ sides k, q (v,g)) = if v ∈ A then 1 else 0 := by
      by_cases va : v ∈ A <;> simp [q, va, fk]
    rw [row, eq, Finset.sum_insert (by simpa using xy : x ∉ ({y} : Finset V)),
      Finset.sum_singleton, sum, sum]
  have p : row ends sides q e % 2 = row ends sides (fun _ => 0) e % 2 := by
    apply h.parity
    intro k ne
    by_cases fk : f ∈ sides k
    · obtain ⟨x, y, xy, eq⟩ := Finset.card_eq_two.mp (h.ends2 k)
      have xx : x ∈ ends k := by rw [eq]; simp
      have yy : y ∈ ends k := by rw [eq]; simp
      have a : x ∈ A ↔ y ∈ A := by
        constructor
        · intro hx
          by_contra hy
          exact ne (single k fk ⟨x, xx, y, yy, hx, hy⟩)
        · intro hy
          by_contra hx
          exact ne (single k fk ⟨y, yy, x, xx, hy, hx⟩)
      rw [formula k fk xy eq]
      by_cases hy : y ∈ A <;> simp [row, a, hy]
    have z (x : V) : (∑ g ∈ sides k, q (x,g)) = 0 := by
      by_cases xa : x ∈ A <;> simp [q, xa, fk]
    simp [row, z]
  obtain ⟨x, hx, y, hy, a, b⟩ := cross
  have ne : x ≠ y := fun eq => b (eq ▸ a)
  rw [formula e hf ne (pair_of_mem (h.ends2 e) hx hy ne)] at p
  simp [row, a, b] at p

theorem complement_connected {D : Finset E} (g : Grown sides Finset.univ D) :
    Connected ends (Finset.univ \ D) := by
  intro A ha hb
  by_contra hn
  let J := Finset.univ.filter (fun e => Crosses (ends e) A)
  have sub : J ⊆ D := by
    intro e he
    by_contra out
    exact hn ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, out⟩, (Finset.mem_filter.mp he).2⟩
  obtain ⟨k, hk, ck⟩ := h.connected A ha hb
  have ne : J.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨hk, ck⟩⟩
  obtain ⟨f, e, he, fe, one⟩ := g.leaf sub ne
  exact h.no_single A f e fe (Finset.mem_filter.mp he).2 (fun k fk ck =>
    one k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ck⟩) fk)

theorem lower [Nonempty F] : Fintype.card V + Fintype.card F ≤ Fintype.card E + 2 := by
  obtain ⟨v, _⟩ := h.everyF (Classical.arbitrary F)
  have : Nonempty V := ⟨v⟩
  obtain ⟨D, sub, g⟩ := h.dual.spanning h.sides2
  obtain ⟨P, inc, t⟩ := (h.complement_connected g).spanning h.ends2
  have split := Finset.card_sdiff_add_card_eq_card sub
  rw [Finset.card_univ] at split
  have bound := Finset.card_le_card inc
  have dt := g.tree.2
  have pt := t.tree.2
  omega

end SurfaceExact.AtlasCore
end
