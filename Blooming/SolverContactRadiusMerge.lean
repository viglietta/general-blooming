import SolverScaleOdd
import SolverParamMachine

namespace Bridge.Workspace.Envelope
open Rewrite Finset ScaleMerge
noncomputable section

def param (n M N : ℕ) : Powers := fun i u j =>
  if i < n then 0 else if j = 0 then u % (M+1) else u / (M+1) % (N+1)

variable {n D M N R : ℕ} {g : Fin n → Polar.Table} {q : Polar.Table} {e : ℕ → ℕ → ℕ}

theorem degree (M N : ℕ) (he : ∀ l < R, weight n (e l) ≤ D) :
    Param.Degree 2 (n+1) D (M+N) (ScaleMerge.length D 0 M R) (param n M N)
      (spatial n D 0 M R e) := by
  intro i hi u hu
  refine ⟨(ScaleMerge.degree 0 M he i hi u hu).1,?_⟩
  intro j _
  unfold param
  split
  · exact Nat.zero_le _
  split
  · exact (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))).trans (Nat.le_add_right _ _)
  · exact (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))).trans (Nat.le_add_left _ _)

theorem solve {T y : ℕ → ℝ}
    (axis : ∀ i : Fin n, y i.val ^ (D+1) =
      ∑ b ∈ range (D+1), ∑ j ∈ range (0+1), (g i b j : ℝ) * (0:ℝ) ^ j * y i.val ^ b)
    (test : y n ^ (D+1) =
      ∑ l ∈ range R, ∑ j ∈ range (M+1),
        (q l j : ℝ) * (T 0 ^ j * T 1 ^ (l % (N+1))) * Polar.mon n y (e l)) :
    Param.Solves 2 (n+1) D (ScaleMerge.length D 0 M R) (param n M N) (spatial n D 0 M R e)
      (coefficients D 0 M R g q) T y := by
  intro i hi
  by_cases h : i < n
  · rw [axis ⟨i,h⟩]
    symm
    apply rectangular (Nat.le_add_right _ _)
    · intro u hu
      have bd : u ≤ D := by omega
      simp [param,coefficients,spatial,h,bd,Polar.mon,unit,hi,Nat.mod_one]
    · intro u hu
      have bd : ¬u ≤ D := by omega
      simp [coefficients,h,bd]
  · have eq : i = n := by omega
    subst i
    rw [test]
    symm
    apply rectangular (Nat.le_add_left _ _)
    · intro u hu
      unfold spatial
      simp only [ite_eq_right h,ite_eq_left hu,tail_mon]
      have pm : Polar.mon 2 T (param n M N n u) =
          T 0 ^ (u%(M+1)) * T 1 ^ (u/(M+1)%(N+1)) := by
        simp [Polar.mon,param,prod_range_succ]
      simp [pm,coefficients,hu,mul_assoc]
    · intro u hu
      simp [coefficients,hu]

open Complexity
variable {X : Type} {s : X → Word} {n M N : X → ℕ}

theorem param_space (hn : Short s n) (hM : Short s M) (hN : Short s N) :
    FastPowers s (fun x => param (n x) (M x) (N x)) := by
  intro Y u x i v j ctx hi hv hj
  have m := hM.succ.lift x ctx
  apply (Short.cond (hi.lt_bit (hn.lift x ctx)) (Short.const _ 0)
    (Short.cond hj.zero_bit (hv.rem m) ((hv.div m).rem (hN.succ.lift x ctx)))).change
  intro y
  simp [param]

#print axioms solve
#print axioms param_space
end
end Bridge.Workspace.Envelope
