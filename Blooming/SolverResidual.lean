import SolverEquation
import SolverUnary
import CompileNodes

namespace Bridge.Workspace.Space
open Complexity ConvexUnfolding GateInit LeanCanny.ETR
open FiniteDrawing.Compile.Serial (one_poly one_eq two_eq unary_poly unary_ok beginNode)
open Emit (ones ones_length)

variable {X : Type} {s : X → Word} {i j : X → ℕ} {a b : X → Term}

theorem onesOfShort (hi : Short s i) (hj : Space s (fun x => ones (j x)))
    (h : ∀ x, i x ≤ j x) : Space s (fun x => ones (i x)) := by
  obtain ⟨w,hw,e⟩ := hi
  obtain ⟨c,k,bound⟩ := hj.length
  let push : Word → Word := fun v => true :: v
  have run (n : ℕ) : push^[n] [] = ones n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih]
      exact (List.replicate_succ ..).symm
  have loop := Space.iterate (s := fun v : Word => v) (fun _ => []) push w
    (Space.poly (const_poly [])) (Space.poly (cat_poly (const_poly [true]) polyTime_id))
    hw (PolynomialBound.power c k) (by
      intro x t ht
      rw [run,ones_length]
      exact (ht.trans ((e x).le.trans (h x))).trans (by simpa only [ones_length] using bound x))
  exact loop.change fun x => by rw [run,e]

theorem variableTerm (hi : Space s (fun x => ones (i x))) :
    Space s (fun x => (Term.var (i x)).toData.toBits) := by
  apply (hi.map (one_poly 1 unary_poly)).change
  intro x
  rw [unary_ok,one_eq]
  rfl

theorem addTerm (ha : Space s (fun x => (a x).toData.toBits))
    (hb : Space s (fun x => (b x).toData.toBits)) :
    Space s (fun x => (Term.add (a x) (b x)).toData.toBits) := by
  apply ((((Space.poly (const_poly (beginNode 2))).cat ha).cat hb).cat
    (Space.poly (const_poly [true]))).change
  exact fun x => two_eq 2 (a x).toData (b x).toData

theorem mulTerm (ha : Space s (fun x => (a x).toData.toBits))
    (hb : Space s (fun x => (b x).toData.toBits)) :
    Space s (fun x => (Term.mul (a x) (b x)).toData.toBits) := by
  apply ((((Space.poly (const_poly (beginNode 3))).cat ha).cat hb).cat
    (Space.poly (const_poly [true]))).change
  exact fun x => two_eq 3 (a x).toData (b x).toData

theorem residual (ha : Space s (fun x => (a x).toData.toBits))
    (hb : Space s (fun x => (b x).toData.toBits)) :
    Space s (fun x => (FiniteDrawing.Signs.residual (a x) (b x)).toData.toBits) := by
  have neg : Space s (fun _ => (Term.const (-1)).toData.toBits) := Space.poly (const_poly _)
  have gap := (ha.mulTerm hb).addTerm neg
  exact (gap.mulTerm gap).mulTerm ((ha.mulTerm ha).addTerm (hb.mulTerm hb))

#print axioms onesOfShort
#print axioms variableTerm
#print axioms residual
end Bridge.Workspace.Space
