import SolverContactRadiusReady
import SolverAddressCommon
import SolverETRParseSplit

namespace Bridge.Workspace.Param.Address.Layered
open Complexity ConvexUnfolding FiniteDrawing.FiniteZero Thom Sweep
open SourceSpace (Bits)
open Emit (ones)
open scoped Classical
noncomputable section

variable {X : Type} {s : X → Word} {r : X → Query} {d : ∀ x, SweepData (r x)}
    {i j : ∀ x, Bits ((d x).w+1)}

theorem usable_space (a : Input s r d) {v : X → ℕ} (h : Short s v) :
    Space s (fun x => [decide (usable (d x) (v x))]) := by
  apply ((h.le_bit (Short.const s 1)).orDecide (active_space a h)).change
  intro x
  simp only [List.cons.injEq,and_true]
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,usable]

theorem body_read {w : X → ℕ} {i : ∀ x, Bits (w x+1)} (hi : Space s (fun x => (i x).val)) :
    Space s (fun x => (body (i x)).val) := hi.map (Emit.tail_poly polyTime_id)

theorem allowed_space (a : Ready s r d) (hi : Space s (fun x => (i x).val)) :
    Space s (fun x => [decide (allowed (d x) (i x))]) :=
  usable_space a.toInput (Short.ofWord (body_read (i:=i) hi))

theorem same_body {w : X → ℕ} {i j : ∀ x, Bits (w x+1)} (hi : Space s (fun x => (i x).val)) (hj : Space s (fun x => (j x).val)) :
    Space s (fun x => [decide (body (i x) = body (j x))]) := by
  apply (ETRParse.equal (body_read (i:=i) hi) (body_read (i:=j) hj)).change
  intro x
  simp only [List.cons.injEq,and_true]
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  exact Subtype.ext_iff.symm

theorem anchor_read (a : Ready s r d) (hi : Space s (fun x => (i x).val)) :
    VectorRead (n:=fun x => (r x).n) s (fun x => anchor (d x) (i x)) := by
  have addr := Short.ofWord (body_read (i:=i) hi)
  have bit : Space s (fun x => [decide (side (i x) = true)]) := by
    apply (hi.map (Emit.head_poly polyTime_id)).change
    intro x
    simp [side]
  intro Y t x k ctx hk
  obtain ⟨L⟩ := (a.read addr false).vector x k ctx hk
  obtain ⟨R⟩ := (a.read addr true).vector x k ctx hk
  let p (y : Y) := side (i (x y)) = true
  have h := LevelCode.guard (p:=p) L (bit.lift x ctx) (R.lift Subtype.val (Space.id _))
  have eq : (fun y => anchor (d (x y)) (i (x y)) (k y)) =
      (fun y => if _ : p y then
        (trace (d (x y)) (Controller.value (body (i (x y))).val)).port true (k y)
        else (trace (d (x y)) (Controller.value (body (i (x y))).val)).port false (k y)) := by
    funext y
    by_cases e : p y
    · rw [dite_eq_left e,anchor,show side (i (x y)) = true from e]
    · rw [dite_eq_right e,anchor,show side (i (x y)) = false from Bool.eq_false_iff.mpr e]
  rw [eq]
  exact h

#print axioms allowed_space
#print axioms same_body
#print axioms anchor_read
end
end Bridge.Workspace.Param.Address.Layered
