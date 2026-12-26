import SurfaceReverseSquare

noncomputable section
namespace SurfaceExact.AtlasCore
open scoped Classical

variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F]
variable {ends : E → Finset V} {sides : E → Finset F}

private def bit (ends : E → Finset V) (sides : E → Finset F) (a : V × F → Bool) (e : E) :=
  decide (row ends sides (fun p => (a p).toNat) e % 2 = 1)

private def rep (ends : E → Finset V) (sides : E → Finset F)
    (edge : E) (r : E → Bool) : V × F → Bool :=
  Classical.epsilon fun a => ∀ e, e ≠ edge → bit ends sides a e = r e

private def decode (ends : E → Finset V) (sides : E → Finset F) (edge : E) (vert : V)
    (t : (E → Bool) × (V → Bool) × (F → Bool)) :
    (Corner ends sides → Bool) × Bool × Bool :=
  (fun u => rep ends sides edge t.1 u.val ^^ (t.2.1 u.val.1 ^^ t.2.2 u.val.2),
    t.1 edge, t.2.1 vert)

variable (h : AtlasCore ends sides)
include h

private theorem rep_diff (ex : AllExact ends sides) (edge : E) (r : E → Bool)
    (a : V × F → Bool) (ok : ∀ e, e ≠ edge → bit ends sides a e = r e) :
    ∃ p : V → Bool, ∃ q : F → Bool, ∀ x f, Incident ends sides x f →
      (a (x,f) ^^ rep ends sides edge r (x,f)) = (p x ^^ q f) := by
  have spec : ∀ e, e ≠ edge → bit ends sides (rep ends sides edge r) e = r e :=
    Classical.epsilon_spec (p := fun b => ∀ e, e ≠ edge → bit ends sides b e = r e) ⟨a, ok⟩
  have agree (e : E) (ne : e ≠ edge) :
      row ends sides (fun x => (a x).toNat) e % 2 =
      row ends sides (fun x => (rep ends sides edge r x).toNat) e % 2 := by
    have same := (ok e ne).trans (spec e ne).symm
    rw [bit, bit, decide_eq_decide] at same
    omega
  apply h.difference ex
  intro e
  by_cases ne : e = edge
  · subst e
    exact h.parity edge agree
  exact agree e ne

private theorem onto (ex : AllExact ends sides) (edge : E) (vert : V) :
    Function.Surjective (decode ends sides edge vert) := by
  rintro ⟨w, i, j⟩
  let a : V × F → Bool := fun v =>
    if hv : Incident ends sides v.1 v.2 then w ⟨v,hv⟩ else false
  let r := fun e => if e = edge then i else bit ends sides a e
  obtain ⟨p, q, same⟩ := h.rep_diff ex edge r a (by intro e ne; simp [r, ne])
  let shift := p vert ^^ j
  refine ⟨⟨r, fun x => p x ^^ shift, fun f => q f ^^ shift⟩, ?_⟩
  unfold decode
  apply Prod.ext
  · funext u
    have h' := same u.val.1 u.val.2 u.property
    have idw : a (u.val.1,u.val.2) = w u := dite_eq_left u.property
    rw [idw] at h'
    exact (show ∀ a b p q t : Bool, (a ^^ b) = (p ^^ q) →
      (b ^^ ((p ^^ t) ^^ (q ^^ t))) = a by decide) _ _ _ _ shift h'
  · apply Prod.ext
    · exact ite_eq_left rfl
    exact (show ∀ a b : Bool, (a ^^ (a ^^ b)) = b by decide) (p vert) j

theorem upper [Nonempty F] (ex : AllExact ends sides) :
    Fintype.card E + 2 ≤ Fintype.card V + Fintype.card F := by
  obtain ⟨x, e, _, _⟩ := h.everyF (Classical.arbitrary F)
  have n := Fintype.card_le_of_surjective _ (h.onto ex e x)
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, h.card_corners] at n
  have k : 2 ^ (Fintype.card E * 2 + 2) ≤
      2 ^ (Fintype.card E + (Fintype.card V + Fintype.card F)) := by
    rw [Nat.pow_add, Nat.pow_add 2 (Fintype.card E), Nat.pow_add 2 (Fintype.card V)]
    exact n
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp k
  omega

theorem euler [Nonempty F] (ex : AllExact ends sides) :
    Fintype.card V + Fintype.card F = Fintype.card E + 2 :=
  le_antisymm h.lower (h.upper ex)

theorem atlas [Nonempty F] (ex : AllExact ends sides) : Atlas ends sides :=
  ⟨⟨h.ends2, h.sides2, h.around, h.connected, h.euler ex⟩,
    h.dual, h.links, h.rims, h.everyV, h.everyF⟩

end SurfaceExact.AtlasCore
end
