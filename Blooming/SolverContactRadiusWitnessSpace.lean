import SolverContactRadiusWitnessCode

namespace FiniteDrawing.FiniteZero.ContactRadius.Shell.Pair
open Complexity Bridge.GateInit Bridge.Workspace LeanCanny.ETR Set
open SectionTerms (locus)
open BoxSyntax (square_space minus_space)
open Boundary.Syntax (total_space)
open Bridge.Emit (ones)
noncomputable section

variable {X : Type} {s : X → Word} {n m k d off i j : X → ℕ} {P Q : X → Term}

theorem block_space (hn : Space s (fun x => ones (n x)))
    (ho : Space s (fun x => ones (off x))) (hp : Space s (fun x => (P x).toData.toBits)) :
    Space s (fun x => (block (n x) (off x) (P x)).toData.toBits) := by
  apply hp.replaceTerm (v:=fun x => place (n x) (off x))
  intro Y u x i ctx hi
  have le := (Short.ofUnary hi).lt_bit (Short.ofUnary (hn.lift x ctx))
  have zero : Space u (fun _ => (Term.const 0).toData.toBits) := Space.poly (const_poly _)
  apply (le.cond ((ho.lift x ctx).unaryAdd hi).variableTerm zero).change
  intro y
  by_cases h : i y < n (x y) <;> simp [place,h]

theorem diff_space (hp : Space s (fun x => (P x).toData.toBits))
    (hq : Space s (fun x => (Q x).toData.toBits)) :
    Space s (fun x => (diff (P x) (Q x)).toData.toBits) :=
  square_space (minus_space hp hq)

theorem meter_space (hd : Space s (fun x => ones (d x)))
    (hm : Space s (fun x => ones (m x))) :
    Space s (fun x => (meter (d x) (m x)).toData.toBits) :=
  square_space ((hd.unaryAdd hd).unaryAdd hm).variableTerm

theorem checks_space (hd : Space s (fun x => ones (d x)))
    (hm : Space s (fun x => ones (m x))) :
    Space s (fun x => (Boundary.Syntax.total (check (d x) (m x)) (m x)).toData.toBits) := by
  apply total_space (f:=fun x => check (d x) (m x)) hm
  intro Y u x i ctx hi
  have p := hd.lift x ctx
  exact diff_space ((meter_space hd hm).lift x ctx)
    ((diff_space hi.unarySucc.variableTerm (p.unaryAdd hi.unarySucc).variableTerm).addTerm
      (square_space ((p.unaryAdd p).unaryAdd hi).variableTerm))

theorem side_space (hn : Space s (fun x => ones (n x)))
    (ho : Space s (fun x => ones (off x))) (hi : Space s (fun x => ones (i x)))
    (hj : Space s (fun x => ones (j x))) :
    Space s (fun x => (side (n x) (off x) (i x) (j x)).toData.toBits) :=
  diff_space ((block_space hn ho (radial_space hn)).addTerm (square_space hi.variableTerm))
    (hn.unarySucc.unaryAdd hj).variableTerm

theorem outer_space (hk : Space s (fun x => ones (k x))) :
    Space s (fun x => ones (outer (k x))) := ((hk.unaryAdd hk).unaryAdd hk).unarySucc

theorem len_space (hn : Space s (fun x => ones (n x))) (hk : Space s (fun x => ones (k x))) :
    Space s (fun x => ones (len (n x) (k x))) := width_space hn (outer_space hk)

theorem packet_space (hn : Space s (fun x => ones (n x))) (hk : Space s (fun x => ones (k x)))
    (hp : Space s (fun x => (P x).toData.toBits)) :
    Space s (fun x => (code (n x) (outer (k x)) (P x)).toData.toBits) :=
  code_space hn (outer_space hk) hp

theorem equation_space (hn : Space s (fun x => ones (n x))) (hm : Space s (fun x => ones (m x)))
    (hk : Space s (fun x => ones (k x))) (hp : Space s (fun x => (P x).toData.toBits)) :
    Space s (fun x => (equation (n x) (m x) (k x) (P x)).toData.toBits) := by
  have D := len_space hn hk
  have A := packet_space hn hk hp
  have idx := ((D.unaryAdd D).unaryAdd hm).unarySucc
  have first := square_space (block_space D (Space.unaryConst s 0) A)
  have second := square_space (block_space D D A)
  have left := side_space hn (Space.unaryConst s 1) idx hk
  have right := side_space hn D.unarySucc idx.unarySucc ((hk.unaryAdd hk).unaryAdd hk)
  have one : Space s (fun _ => (Term.const 1).toData.toBits) := Space.poly (const_poly _)
  have unit := diff_space ((meter_space D hm).mulTerm
    (hn.unarySucc.unaryAdd (hk.unaryAdd hk)).variableTerm) one
  exact first.addTerm (second.addTerm
    (left.addTerm (right.addTerm (unit.addTerm (checks_space D hm)))))

#print axioms packet_space
#print axioms equation_space
end
end FiniteDrawing.FiniteZero.ContactRadius.Shell.Pair
