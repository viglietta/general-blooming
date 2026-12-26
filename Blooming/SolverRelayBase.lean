import SolverRelayCode
import SolverAddressFinite
import SolverContactRadiusLayers

namespace Bridge.Workspace.Relay.Machine
open ConvexUnfolding GateInit Complexity Param FiniteDrawing.FiniteZero Thom
open Emit (ones)
open scoped Classical
noncomputable section

variable {X : Type} {D : Data X} {s : X → Word} {N : X → ℕ}
variable (M : Machine D s N)

theorem live : Space M.code (fun a => [decide (0 < a.rank)]) := by
  obtain ⟨ctx,k,stop,_⟩ := M.unpack
  have lt := (Short.ofUnary k).lt_bit (Short.ofUnary (M.dim.lift Task.x ctx))
  apply (stop.cond (Space.poly (const_poly [false])) lt).change
  intro a
  cases e : a.stop <;> simp [Task.rank,e]

theorem bit (d : Sweeps D) :
    Space M.code (fun a => [if a.rank = 0 then accepts d a else false]) := by
  obtain ⟨ctx,_,stop,answer,_⟩ := M.unpack
  have eq := VectorRead.same (Short.ofUnary (M.dim.lift Task.x ctx)) M.read.1 M.read.2
  have last := stop.cond answer eq
  apply (M.live.cond (Space.poly (const_poly [false])) last).change
  intro a
  by_cases h : a.rank = 0
  · rw [base d h,Task.base]
    cases a.stop <;> simp [h]
  · simp [h,Nat.pos_of_ne_zero h]

variable {Y : Type} {u : Y → Word} {x : Y → X} {z : ∀ y, Fin (D.n (x y)) → ℝ}

include M in
theorem listed (ctx : Space u (fun y => s (x y))) (read : VectorRead u z) :
    Space u (fun y => [decide (D.listed (x y) (z y))]) := by
  let test (y : Y) (i : Fin (D.n (x y))) := (D.p (x y)).eval (z y i) = 0
  have h := Short.all_Fin (Short.ofUnary (M.dim.lift x ctx)) test (by
    intro Z t y i link hi
    obtain ⟨A⟩ := read y i link hi
    apply (hits_list (M.codes.roots.lift (x ∘ y) (ctx.lift y link)) A).change
    intro o
    simp only [List.cons.injEq,and_true]
    rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    exact Iff.rfl)
  apply h.change
  intro y
  simp only [List.cons.injEq,and_true]
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  exact Iff.rfl

#print axioms bit
#print axioms listed
end
end Bridge.Workspace.Relay.Machine
