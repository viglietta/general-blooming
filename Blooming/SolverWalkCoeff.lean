import SolverWalkProduct
import SolverToeplitz

namespace Bridge.Workspace.Walk
open Complexity
open Emit (ones)

variable {X : Type} {s : X → Word} {m n i j : X → ℕ}
variable {A : X → ℕ → ℕ → ℕ → ℤ} {f : X → ℕ → ℕ → ℤ}

theorem Sequence.entry (h : Sequence s A) (hm : Space s (fun x => ones (m x)))
    (hn : Short s n) (hi : Short s i) (hj : Short s j)
    (li : ∀ x, i x < 2^(m x)) (lj : ∀ x, j x < 2^(m x)) :
    ExactInt s (fun x => ordered (m x) (A x) (n x) (i x) (j x)) := by
  obtain ⟨_,hk,le⟩ := hn.indexWidth
  have a : Sequence s (fun x => padFamily (A x) (n x)) := by
    intro Y u x t i j hx ht hi hj
    apply (ExactInt.cond (ht.lt_bit (hn.lift x hx)) (h x hx ht hi hj) (identity_entry hi hj)).change
    intro y
    by_cases e : t y < n (x y) <;> simp [padFamily,e]
  apply (a.block hm hk hi hj li lj).change
  intro x
  rw [ordered_padFamily _ _ _ _ _ _ (lj x),min_eq_right (le x).le]

theorem Entries.coefficient (h : Entries s f) (hn : Short s n) (hj : Short s j) :
    ExactInt s (fun x => coeffs (f x) (n x) (j x)) := by
  obtain ⟨m,hm,lj⟩ := hj.indexWidth
  have t : Sequence s (fun x r => toeplitz (f x r)) := by
    intro Y u x r a b hx hr ha hb
    apply (ExactInt.cond (ha.le_bit hb) (h x hx hr (hb.sub ha)) (ExactInt.const u 0)).change
    intro y
    simp [toeplitz]
  exact (t.entry hm hn (Short.const s 0) hj (fun _ => Nat.two_pow_pos _) lj).change
    fun x => ordered_toeplitz _ _ _ _ (lj x)

theorem product_coefficient {P : X → ℕ → Polynomial ℤ}
    (h : Entries s (fun x r a => (P x r).coeff a)) (hn : Short s n) (hj : Short s j) :
    ExactInt s (fun x => (∏ r ∈ Finset.range (n x), P x r).coeff (j x)) :=
  (h.coefficient hn hj).change fun _ => coeffs_prod _ _ _

theorem product_sign {P : Word → ℕ → Polynomial ℤ} {n j : Word → ℕ}
    (h : Entries id (fun x r a => (P x r).coeff a)) (hn : Short id n) (hj : Short id j) :
    TapeSpace.InPSPACE (fun x => (∏ r ∈ Finset.range (n x), P x r).coeff (j x) < 0) :=
  (language_iff _).mpr ⟨_,(product_coefficient (P:=P) h hn hj).sign,
    fun _ => decide_eq_true_iff.symm⟩

#print axioms Sequence.entry
#print axioms Entries.coefficient
#print axioms product_sign
end Bridge.Workspace.Walk
