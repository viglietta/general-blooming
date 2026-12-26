import SolverTriangularAppend
import SolverRationalGrid
import SolverPolarGrid

namespace Bridge.Workspace.Triangular.Menu
open Complexity FiniteDrawing.FiniteZero Thom Rational Finset
noncomputable section

def joint {i : ℕ} (M : Menu i) (j : ℕ) (v : Fin (i+1) → ℝ) :=
  M.eqn j (fun l => v ⟨l.val,l.isLt.trans (Nat.lt_succ_self i)⟩) (v ⟨i,Nat.lt_succ_self _⟩)

theorem joint_append {i : ℕ} (M : Menu i) (j : ℕ) (z : Fin i → ℝ) (v : ℝ) :
    joint M j (append z v) = M.eqn j z v := by
  have eq : (fun l : Fin i => append z v ⟨l.val,l.isLt.trans (Nat.lt_succ_self i)⟩) = z := by
    funext l
    simp [append]
  rw [joint,eq]
  simp [append]

theorem bound_append {i d : ℕ} {f : (Fin (i+1) → ℝ) → ℝ} (h : Degree d f)
    (z : Fin i → ℝ) : Bounded d (fun t => f (append z t)) := by
  induction h with
  | const => exact .const _
  | coord j =>
    by_cases lt : j.val < i
    · simp only [append,dite_eq_left lt]
      exact (Bounded.const _).mono (Nat.zero_le _)
    · simp only [append,dite_eq_right lt]
      simpa using Bounded.linear 1
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | raise _ le a => exact a.mono le

theorem finite_witness {i : ℕ} (M : Menu i) (j : ℕ) (z : Fin i → ℝ) :
    (∃ t, M.eqn j z t ≠ 0) ↔ ∃ a < M.deg+1, M.eqn j z (a : ℝ) ≠ 0 := by
  refine ⟨?_,fun ⟨a,_,yes⟩ => ⟨a,yes⟩⟩
  rintro ⟨t,ne⟩
  by_contra! zero
  have b : Bounded M.deg (M.eqn j z) := by
    have h : Degree M.deg (joint M j) := M.degree j _ (Nat.lt_succ_self i)
    simpa only [joint_append] using bound_append h z
  obtain ⟨w,hw⟩ := Polar.moment_exists M.deg
  apply mul_ne_zero (Grid.scale_real_pos hw).ne' ne
  rw [← b.interpolate hw]
  apply sum_eq_zero
  intro u _
  apply mul_eq_zero.mpr
  left
  exact sum_eq_zero fun a ha => by rw [zero _ (mem_range.mp ha),zero_mul]

variable {X : Type} {s : X → Word} {r : X → ℕ} {m : ∀ x, Menu (r x)}

theorem Read.lift (h : Read s m) {Y : Type} {u : Y → Word} (x : Y → X)
    (ctx : Space u (fun y => s (x y))) :
    Read (r:=fun y => r (x y)) u (fun y => m (x y)) := by
  refine ⟨h.count.lift x ctx,h.degree.lift x ctx,?_⟩
  intro Z t y a b c hy ha hb hc
  exact h.sample (x ∘ y) (ctx.lift y hy) ha hb hc

#print axioms finite_witness
end
end Bridge.Workspace.Triangular.Menu
