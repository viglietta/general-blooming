import SolverIntFamily
import SolverAnnihilate

namespace Bridge.Workspace.Walk
open Complexity Finset
open Emit (ones)

variable {X : Type} {s : X → Word} {m n : X → ℕ} {A : X → ℕ → ℕ → ℤ}

theorem Entries.factors (h : Entries s A) :
    Entries s (fun x i j => (factor (A x) (range i) i).coeff j) := by
  intro Y u x t j hx ht hj
  have a : Entries u (fun y => A (x y)) := by
    intro Z w z i j hz hi hj
    exact h (x ∘ z) (hx.lift z hz) hi hj
  apply ((identity_entry hj (Short.const u 0)).sub (a.segment_entry ht hj)).change
  intro y
  simp only [identity,factor,coeff_sub,coeff_one,coeff_E]

theorem Entries.series (h : Entries s A) (hn : Short s n) :
    IntFamily s (fun x => (den (A x) (range (n x))).coeff) := by
  intro Y u x j hx hj
  have a : Entries u (fun y => A (x y)) := by
    intro Z w z i j hz hi hj
    exact h (x ∘ z) (hx.lift z hz) hi hj
  have b : Entries u (fun y i k => (factor (A (x y)) (range i) i).coeff k) := a.factors
  exact (b.coefficient (hn.lift x hx) hj).change fun _ => (den_coeffs _ _ _).symm

theorem Entries.char (h : Entries s A) (hm : Space s (fun x => ones (m x))) :
    IntFamily s (fun x => characteristic (m x) (A x)) :=
  h.series (Short.two_pow hm)

theorem char_sign {A : Word → ℕ → ℕ → ℤ} {m j : Word → ℕ}
    (h : Entries id A) (hm : Space id (fun x => ones (m x))) (hj : Short id j) :
    TapeSpace.InPSPACE (fun x => characteristic (m x) (A x) (j x) < 0) := by
  have a : IntFamily id (fun x => characteristic (m x) (A x)) := h.char hm
  exact (language_iff _).mpr ⟨_,(a.get hj).sign,fun _ => decide_eq_true_iff.symm⟩

#print axioms Entries.char
#print axioms char_sign
end Bridge.Workspace.Walk
