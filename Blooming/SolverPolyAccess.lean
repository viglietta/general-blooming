import SolverPolyDegree
import SolverLast

namespace FiniteDrawing.FiniteZero.Thom
open Bridge.Workspace Complexity

def PolyAccess {X : Type} (s : X → Word) (P : X → Poly) : Prop :=
  ∃ p : X → ℕ → ℤ, IntFamily s p ∧ ∀ x j, (p x j : ℝ) = (P x).coeff j

variable {X Y : Type} {s : X → Word} {u : Y → Word} {P : X → Poly}

theorem PolyAccess.lift (h : PolyAccess s P) (x : Y → X)
    (hx : Space u (fun y => s (x y))) : PolyAccess u (fun y => P (x y)) := by
  obtain ⟨p,hp,e⟩ := h
  exact ⟨_,IntFamily.lift hp x hx,fun y => e (x y)⟩

theorem PolyAccess.degree (h : PolyAccess s P) {D : X → ℕ}
    (hd : Short s D) (b : ∀ x, natDegree (P x) ≤ D x) :
    Short s (fun x => natDegree (P x)) := by
  obtain ⟨p,hp,e⟩ := h
  apply (hp.last hd).change
  intro x
  apply le_antisymm
  · have all (n : ℕ) : lastNZ (p x) n ≤ natDegree (P x) := by
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih =>
        rw [lastNZ]
        split
        · exact ih
        · rename_i ne
          apply support_le
          rw [Polynomial.mem_support_iff,← e]
          exact_mod_cast ne
    exact all _
  · by_cases h0 : P x = 0
    · simp [h0,natDegree]
    exact lastNZ_max _ _ _ (b x) (fun bad => lc_ne h0 (by
      rw [lc,← e,bad,Int.cast_zero]))

#print axioms PolyAccess.degree
end FiniteDrawing.FiniteZero.Thom
