import SurfaceReverse

noncomputable section
namespace SurfaceExact
open scoped Classical

variable {V E F : Type}
variable {ends : E → Finset V} {sides : E → Finset F}

abbrev Corner (ends : E → Finset V) (sides : E → Finset F) :=
  {p : V × F // Incident ends sides p.1 p.2}

namespace AtlasCore

def row (ends : E → Finset V) (sides : E → Finset F) (q : V × F → ℕ) (e : E) :=
  ∑ x ∈ ends e, ∑ f ∈ sides e, q (x,f)

theorem row_pair {e : E} {x y : V} {f g : F} (q : V × F → ℕ)
    (xy : x ≠ y) (a : ends e = {x,y}) (fg : f ≠ g) (b : sides e = {f,g}) :
    row ends sides q e = (q (x,f) + q (x,g)) + (q (y,f) + q (y,g)) := by
  simp only [row, a, b, Finset.sum_insert (by simpa using xy : x ∉ ({y} : Finset V)),
    Finset.sum_insert (by simpa using fg : f ∉ ({g} : Finset F)), Finset.sum_singleton]

variable [Fintype V] [Fintype E] [Fintype F]
variable (h : AtlasCore ends sides)

theorem row_total (q : V × F → ℕ) :
    (∑ e, row ends sides q e) = ∑ p : V × F, (corners ends sides p.1 p.2).card * q p := by
  have eq (e : E) : row ends sides q e =
      ∑ p : V × F, if p.1 ∈ ends e ∧ p.2 ∈ sides e then q p else 0 := by
    rw [Fintype.sum_prod_type]
    have v : Finset.univ.filter (fun x => x ∈ ends e) = ends e := by ext; simp
    have w : Finset.univ.filter (fun f => f ∈ sides e) = sides e := by ext; simp
    rw [row, ← v, ← w, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_filter]
    by_cases k : x ∈ ends e <;> simp [k]
  simp_rw [eq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.sum_filter, Finset.sum_const, Nat.nsmul_eq_mul]
  rfl

include h

theorem total (q : V × F → ℕ) :
    (∑ e, row ends sides q e) =
      2 * ∑ p ∈ Finset.univ.filter (fun p : V × F => Incident ends sides p.1 p.2), q p := by
  rw [row_total, Nat.two_mul, ← Finset.sum_add_distrib, Finset.sum_filter]
  apply Finset.sum_congr rfl
  rintro ⟨x, f⟩ _
  have eq : Incident ends sides x f ↔ 0 < (corners ends sides x f).card := by
    rw [Finset.card_pos, Finset.Nonempty]
    simp [corners, Incident]
  rcases h.around x f with k | k <;> simp [eq, k, Nat.two_mul]

theorem card_corners : Fintype.card (Corner ends sides) = Fintype.card E * 2 := by
  have eq := h.total (fun _ => 1)
  simp only [row, Finset.sum_const, Nat.nsmul_eq_mul, mul_one, h.ends2, h.sides2,
    Finset.card_univ] at eq
  rw [Fintype.card_subtype (fun p : V × F => Incident ends sides p.1 p.2)]
  omega

theorem even (q : V × F → ℕ) : (∑ e, row ends sides q e) % 2 = 0 := by
  rw [h.total]
  omega

end AtlasCore
end SurfaceExact
end
