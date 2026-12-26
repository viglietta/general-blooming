import SurfaceReverseParity

noncomputable section
namespace SurfaceExact.AtlasCore
open scoped Classical

variable {V E F : Type}
variable {ends : E → Finset V} {sides : E → Finset F}

private def bits (a : V × F → Bool) (v : V → E → Bool) (w : E → F → Bool) :
    Node V E F → Node V E F → Bool
  | .inl x, .inr (.inl e) => v x e
  | .inr (.inl e), .inl x => v x e
  | .inr (.inl e), .inr (.inr f) => w e f
  | .inr (.inr f), .inr (.inl e) => w e f
  | .inl x, .inr (.inr f) => a (x,f)
  | .inr (.inr f), .inl x => a (x,f)
  | _, _ => false

private def localBit (v : V → E → Bool) (w : E → F → Bool) (a : Flag ends sides) :
    Node V E F → Bool
  | .inl _ => v a.x a.e
  | .inr (.inl _) => false
  | .inr (.inr _) => w a.e a.f

private theorem decompose (ex : AllExact ends sides) (a : V × F → Bool)
    (v : V → E → Bool) (w : E → F → Bool)
    (glue : ∀ x e f, x ∈ ends e → f ∈ sides e → a (x,f) = (v x e ^^ w e f)) :
    ∃ p : V → Bool, ∃ q : F → Bool,
      ∀ x f, Incident ends sides x f → a (x,f) = (p x ^^ q f) := by
  have pair (d : Flag ends sides) (i j) (hi : d.has i) (hj : d.has j) :
      bits a v w i j = (localBit v w d i ^^ localBit v w d j) := by
    have eq := glue _ _ _ d.hx d.hf
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
      simp [bits, localBit, eq, Bool.xor_comm]
  have triple (d : Flag ends sides) (i j k) (hi : d.has i) (hj : d.has j) (hk : d.has k) :
      (bits a v w i j ^^ bits a v w j k) = bits a v w i k := by
    rw [pair _ _ _ hi hj, pair _ _ _ hj hk, pair _ _ _ hi hk]
    exact (show ∀ x y z : Bool, ((x ^^ y) ^^ (y ^^ z)) = (x ^^ z) by decide) _ _ _
  obtain ⟨p, valid⟩ := ex _ triple
  refine ⟨fun x => p (.inl x), fun f => p (.inr (.inr f)), ?_⟩
  rintro x f ⟨e, xe, fe⟩
  exact valid ⟨x,e,f,xe,fe⟩ (.inl x) (.inr (.inr f)) (.inl rfl) (.inr (.inr rfl))

private theorem bool_square : ∀ a b c d i j k l : Bool,
    ((a.toNat + b.toNat) + (c.toNat + d.toNat)) % 2 =
      ((i.toNat + j.toNat) + (k.toNat + l.toNat)) % 2 →
    (a ^^ i) = (((b ^^ j) ^^ (d ^^ l)) ^^ (c ^^ k)) := by
  decide

variable [Fintype V] [Fintype E] [Fintype F] (h : AtlasCore ends sides)
include h

theorem difference (ex : AllExact ends sides) (a b : V × F → Bool)
    (same : ∀ e, row ends sides (fun p => (a p).toNat) e % 2 =
      row ends sides (fun p => (b p).toNat) e % 2) :
    ∃ p : V → Bool, ∃ q : F → Bool,
      ∀ x f, Incident ends sides x f → (a (x,f) ^^ b (x,f)) = (p x ^^ q f) := by
  have left (e : E) : ∃ x, x ∈ ends e := Finset.card_pos.mp (by rw [h.ends2]; decide)
  have right (e : E) : ∃ f, f ∈ sides e := Finset.card_pos.mp (by rw [h.sides2]; decide)
  let y := fun e => (left e).choose
  let g := fun e => (right e).choose
  let d := fun p => a p ^^ b p
  apply decompose ex d (fun x e => d (x,g e) ^^ d (y e,g e)) (fun e f => d (y e,f))
  intro x e f xe fe
  by_cases xy : x = y e
  · simp [xy]
  by_cases fg : f = g e
  · rw [fg]
    exact (show ∀ a b : Bool, a = ((a ^^ b) ^^ b) by decide) _ _
  have first := pair_of_mem (h.ends2 e) xe (show y e ∈ ends e from (left e).choose_spec) xy
  have last := pair_of_mem (h.sides2 e) fe (show g e ∈ sides e from (right e).choose_spec) fg
  have k := same e
  rw [row_pair _ xy first fg last, row_pair _ xy first fg last] at k
  exact bool_square _ _ _ _ _ _ _ _ k

end SurfaceExact.AtlasCore
end
