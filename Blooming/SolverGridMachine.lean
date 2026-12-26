import SolverTermValue
import SolverResidual
import SolverDiffMachine
import SolverEquationValues
import SolverTests

namespace Bridge.Workspace.Jet
open Complexity LeanCanny LeanCanny.ETR FiniteDrawing.Signs Finset
open FiniteDrawing.FiniteZero FiniteDrawing.FiniteZero.Reciprocal
open Emit (ones)

variable {X : Type} {s : X → Word} {k D n i u : X → ℕ} {f : X → Formula}

theorem coordinate_space (hk : Short s k) (hd : Short s D) (hu : Short s u) :
    IntFamily s (fun x => coordinate (k x) (D x) (u x)) := by
  intro Y t x j ctx hj
  apply (ExactInt.cond (hj.lt_bit (hk.lift x ctx))
    (Rewrite.digits_space (hd.lift x ctx) (hu.lift x ctx) hj).exactInt
    (ExactInt.const t 0)).change
  intro y
  simp [coordinate]

theorem limit_space (h : Space s (fun x => (f x).toData.toBits)) :
    Short s (fun x => 2*limit (f x)) := by
  have w : Short s (fun x => (f x).toData.size) :=
    (Short.wordLength h).change fun _ => Data.length_toBits _
  have d := (w.add (Short.const s 4)).div (Short.const s 18)
  exact (Short.const s 2).mul (((Short.const s 4).mul d).add (Short.const s 2))

def component (n : ℕ) (f : Formula) (i u t : ℕ) :=
  (eval (coordinate (n+(tests f).length) (2*limit f) u) i
    (residual ((tests f)[t]?.getD (.const 0)) (.var (n+t)))).2

theorem sample_space (hn : Space s (fun x => ones (n x)))
    (h : Space s (fun x => (f x).toData.toBits)) :
    Walk.Entries s (fun x => sample (n x) (f x)) := by
  intro Y v x i u ctx hi hu
  let l (y : Y) := (tests (f (x y))).length
  have hl : Space v (fun y => ones (l y)) := h.testUnaryLength.lift x ctx
  have hk := (hn.lift x ctx).unaryAdd hl
  have hd := (limit_space h).lift x ctx
  have hz : IntFamily v (fun y => coordinate (n (x y)+l y) (2*limit (f (x y))) (u y)) :=
    coordinate_space (Short.ofUnary hk) hd hu
  have a : IntFamily v (fun y t => component (n (x y)) (f (x y)) (i y) (u y) (t % (l y+1))) := by
    intro Z w y t sub ht
    have len := hl.lift y sub
    have idx := ht.rem (Short.ofUnary len).succ
    have small := Space.onesOfShort idx len (fun _ => Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _)))
    have var := ((hn.lift x ctx).lift y sub).unaryAdd small
    have term := ((h.lift x ctx).lift y sub).testAt idx
    exact snd_space (fun a b => ReadTerm.term_space a b)
      (term.residual var.variableTerm) (hz.lift y sub) (hi.lift y sub)
  apply (a.sum (Short.ofUnary hl)).neg.change
  intro y
  unfold sample
  congr 1
  apply sum_congr rfl
  intro t ht
  rw [Nat.mod_eq_of_lt ((mem_range.mp ht).trans (Nat.lt_succ_self _))]
  rfl

#print axioms sample_space
end Bridge.Workspace.Jet
