import SolverWalkPower
import SolverLayer

namespace Bridge.Workspace
open Complexity
open Emit (ones)

variable {X : Type} {s : X → Word} {n m k i j : X → ℕ}

theorem ExactInt.cond {p : X → Bool} {a b : X → ℤ}
    (hp : Space s (fun x => [p x])) (ha : ExactInt s a) (hb : ExactInt s b) :
    ExactInt s (fun x => if p x then a x else b x) := by
  apply (hb.add ((Short.of_bit hp).exactInt.mul (ha.sub hb))).change
  intro x
  cases p x <;> simp

theorem Short.indexWidth (h : Short s n) :
    ∃ w : X → ℕ, Space s (fun x => ones (w x)) ∧ ∀ x, n x < 2^(w x) := by
  obtain ⟨v,hv,e⟩ := h
  exact ⟨_,hv.unaryLength,fun x => (e x) ▸ counter_bound (v x)⟩

namespace Walk

def Sequence (s : X → Word) (A : X → ℕ → ℕ → ℕ → ℤ) : Prop :=
  ∀ {Y : Type} {u : Y → Word} (x : Y → X) {t i j : Y → ℕ},
    Space u (fun y => s (x y)) → Short u t → Short u i → Short u j →
    ExactInt u (fun y => A (x y) (t y) (i y) (j y))

variable {A : X → ℕ → ℕ → ℕ → ℤ} {M : X → ℕ → ℕ → ℤ}

theorem Sequence.layers (h : Sequence s A)
    (hm : Space s (fun x => ones (m x))) (hk : Space s (fun x => ones (k x))) :
    Entries s (fun x => layer (m x) (k x) (A x)) := by
  intro Y u x i j hx hi hj
  have r := (Short.two_pow hm).lift x hx
  have t := (Short.two_pow hk).lift x hx
  have test := (hj.div r).eq_bit ((hi.div r).succ.rem t)
  apply (ExactInt.cond test (h x hx (hi.div r) (hi.rem r) (hj.rem r)) (ExactInt.const u 0)).change
  intro y
  simp [layer]

theorem Sequence.block (h : Sequence s A)
    (hm : Space s (fun x => ones (m x))) (hk : Space s (fun x => ones (k x)))
    (hi : Short s i) (hj : Short s j)
    (li : ∀ x, i x < 2^(m x)) (lj : ∀ x, j x < 2^(m x)) :
    ExactInt s (fun x => ordered (m x) (A x) (2^(k x)) (i x) (j x)) := by
  have a : Entries s (fun x => layer (m x) (k x) (A x)) := h.layers hm hk
  have big (x) : 2^(m x) ≤ 2^(m x + k x) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  apply (a.two_power (hm.unaryAdd hk) hk hi hj
    (fun x => (li x).trans_le (big x)) (fun x => (lj x).trans_le (big x))).change
  intro x
  exact pow_layer _ _ _ _ _ (li x) (lj x)

theorem identity_entry (hi : Short s i) (hj : Short s j) :
    ExactInt s (fun x => identity (i x) (j x)) := by
  apply (Short.of_bit (hi.eq_bit hj)).exactInt.change
  intro x
  by_cases h : i x = j x <;> simp [identity,h]

theorem Entries.power (h : Entries s M)
    (hm : Space s (fun x => ones (m x))) (hn : Short s n)
    (hi : Short s i) (hj : Short s j)
    (li : ∀ x, i x < 2^(m x)) (lj : ∀ x, j x < 2^(m x)) :
    ExactInt s (fun x => pow (m x) (M x) (n x) (i x) (j x)) := by
  obtain ⟨_,hk,le⟩ := hn.indexWidth
  have a : Sequence s (fun x => pad (M x) (n x)) := by
    intro Y u x t i j hx ht hi hj
    apply (ExactInt.cond (ht.lt_bit (hn.lift x hx)) (h x hx hi hj) (identity_entry hi hj)).change
    intro y
    by_cases e : t y < n (x y) <;> simp [pad,e]
  exact (a.block hm hk hi hj li lj).change fun x => ordered_pad _ _ _ _ _ _ (le x).le (lj x)

#print axioms Sequence.block
#print axioms Entries.power
end Walk
end Bridge.Workspace
