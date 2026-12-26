import SurfaceGrowth
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace SurfaceExact
open scoped Classical

variable {V E F : Type}

private theorem sum_even {X : Type} {S : Finset X} {w : X → ℕ}
    (h : ∀ x ∈ S, w x % 2 = 0) : (∑ x ∈ S, w x) % 2 = 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S out ih =>
    rw [Finset.sum_insert out]
    have a := h x (Finset.mem_insert_self _ _)
    have b := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
    omega

private theorem exclusive {X : Type} [Fintype X] {w : X → ℕ}
    (h : (∑ x, w x) % 2 = 0) {x : X} (a : w x = 1)
    (b : ∀ y, y ≠ x → w y % 2 = 0) : False := by
  have even := sum_even (S := Finset.univ.erase x) (w := w)
    (fun y hy => b y (Finset.mem_erase.mp hy).1)
  have add := Finset.add_sum_erase Finset.univ w (Finset.mem_univ x)
  omega

private theorem pair_sum {X : Type} [Fintype X] {s : Finset X} {x y : X}
    (eq : s = {x,y}) (ne : x ≠ y) (A : Set X) :
    (∑ i : X, if i ∈ A ∧ i ∈ s then 1 else 0 : ℕ) =
      (if x ∈ A then 1 else 0) + (if y ∈ A then 1 else 0) := by
  have h : Finset.univ.filter (fun i => i ∈ s) = s := by ext; simp
  calc
    _ = ∑ i ∈ Finset.univ.filter (fun i => i ∈ s), if i ∈ A then 1 else 0 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ s <;> simp [hi]
    _ = _ := by rw [h, eq, Finset.sum_insert (by simpa using ne : x ∉ ({y} : Finset X)), Finset.sum_singleton]

variable [Fintype V] [Fintype E] [Fintype F]
variable {ends : E → Finset V} {sides : E → Finset F}

private noncomputable def weight (ends : E → Finset V) (sides : E → Finset F)
    (A : Set V) (f : F) (e : E) (x : V) : ℕ :=
  if x ∈ A ∧ x ∈ ends e ∧ f ∈ sides e then 1 else 0

theorem Mesh.no_single (h : Mesh ends sides) (A : Set V) (f : F) (e : E)
    (hf : f ∈ sides e) (cross : Crosses (ends e) A)
    (single : ∀ k, f ∈ sides k → Crosses (ends k) A → k = e) : False := by
  have row (x : V) : (∑ k, weight ends sides A f k x) % 2 = 0 := by
    by_cases hx : x ∈ A
    · have eq : (∑ k, weight ends sides A f k x) = (corners ends sides x f).card := by
        rw [corners, Finset.card_eq_sum_ones, Finset.sum_filter]
        simp only [weight, hx, true_and]
      rw [eq]
      rcases h.around x f with hz | ht <;> simp [*]
    · simp [weight, hx]
  have even : (∑ k, ∑ x, weight ends sides A f k x) % 2 = 0 := by
    rw [Finset.sum_comm]
    exact sum_even fun x _ => row x
  apply exclusive even (x := e)
  · obtain ⟨x, hx, y, hy, a, b⟩ := cross
    have ne : x ≠ y := fun eq => b (eq ▸ a)
    have eq := pair_of_mem (h.ends2 e) hx hy ne
    simp only [weight, hf, and_true, pair_sum eq ne, a, b, ite_true, ite_false, add_zero]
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
    simp only [weight, fk, and_true, pair_sum eq xy]
    by_cases hy : y ∈ A <;> simp [a, hy]
  · simp [weight, fk]

theorem Mesh.complement_connected (h : Mesh ends sides) {D : Finset E}
    (g : Grown sides Finset.univ D) : Connected ends (Finset.univ \ D) := by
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

theorem Mesh.cotree (h : Mesh ends sides) {D : Finset E}
    (t : Tree sides D) : Tree ends (Finset.univ \ D) := by
  refine ⟨h.complement_connected (t.grown h.sides2), ?_⟩
  have split := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D)
  rw [Finset.card_univ] at split
  have e := h.euler
  have d := t.2
  omega

theorem Mesh.grow_both (h : Mesh ends sides) {D : Finset E}
    (t : Tree sides D) : Grown ends Finset.univ (Finset.univ \ D) ∧ Grown sides Finset.univ D :=
  ⟨(h.cotree t).grown h.ends2, t.grown h.sides2⟩

theorem Mesh.transpose (h : Mesh ends sides) (dual : Connected sides Finset.univ) :
    Mesh sides ends := by
  refine ⟨h.sides2, h.ends2, ?_, dual, (Nat.add_comm _ _).trans h.euler⟩
  intro f x
  have eq : corners sides ends f x = corners ends sides x f := by
    apply Finset.filter_congr
    intro e _
    exact and_comm
  rw [eq]
  exact h.around x f

theorem Mesh.partition (h : Mesh ends sides) [Nonempty F] (dual : Connected sides Finset.univ) :
    ∃ D : Finset E, Grown ends Finset.univ (Finset.univ \ D) ∧ Grown sides Finset.univ D := by
  obtain ⟨D, _, g⟩ := dual.spanning h.sides2
  exact ⟨D, h.grow_both g.tree⟩

end SurfaceExact
