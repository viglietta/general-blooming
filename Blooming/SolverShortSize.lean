import SolverShort
import SolverQuantify
import SolverPadding

namespace Bridge.Workspace.Short
open Complexity ConvexUnfolding GateInit
open Emit (ones)
open FiniteDrawing.Compile (unary_product)
open FiniteDrawing.Compile.Indexed (ones_add)

theorem unary_power (c k : ℕ) :
    PolyTime (fun w => ones (powerBound c k w.length)) := by
  have step : PolyTime (fun w => ones (w.length + 1)) :=
    polyTime_congr (fun _ => ones_add _ _)
      (cat_poly (repeat_poly true polyTime_id) (const_poly (ones 1)))
  induction k with
  | zero => exact polyTime_congr (fun _ => by simp [powerBound_eq]) (const_poly (ones c))
  | succ k ih =>
    apply polyTime_congr _ (unary_product ih step)
    intro w
    rw [powerBound_eq,powerBound_eq,pow_succ,mul_assoc]

variable {X : Type} {s : X → Word}

theorem two_pow {n : X → ℕ} (h : Space s (fun x => ones (n x))) :
    Short s (fun x => 2^(n x)) :=
  (ofWord h).succ.change fun x => Search.maximum (n x)

theorem exp_bound {f : X → ℕ}
    (h : ∃ p, PolynomialBound p ∧ ∀ x, f x ≤ 2^p (s x).length) :
    ∃ w : X → ℕ, Short s w ∧ ∀ x, f x < w x := by
  obtain ⟨p,⟨c,k,dom⟩,bound⟩ := h
  have size : Space s (fun x => ones (powerBound c k (s x).length)) :=
    Space.poly (unary_power c k)
  exact ⟨_,(two_pow size).succ,fun x =>
    Nat.lt_succ_of_le ((bound x).trans (Nat.pow_le_pow_right (by decide) (dom _)))⟩

theorem width_bound {a : X → ℤ}
    (h : ∃ p, PolynomialBound p ∧ ∀ x, (a x).natAbs ≤ 2^(2^p (s x).length)) :
    ∃ w : X → ℕ, Short s w ∧ ∀ x, (a x).natAbs < 2^w x := by
  obtain ⟨p,hp,bound⟩ := h
  obtain ⟨w,hw,lt⟩ := exp_bound (s:=s) (f:=fun x => 2^p (s x).length) ⟨p,hp,fun _ => le_rfl⟩
  exact ⟨w,hw,fun x => (bound x).trans_lt (Nat.pow_lt_pow_right (by decide) (lt x))⟩

#print axioms unary_power
#print axioms exp_bound
#print axioms width_bound
end Bridge.Workspace.Short
