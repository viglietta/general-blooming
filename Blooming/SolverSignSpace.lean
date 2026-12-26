import SolverResidue
import SolverFraction
import SolverChooseRem
import SolverRoundSign
import SolverBatch
import SolverDecide

namespace Bridge.Workspace
open Complexity
variable {X : Type} {s : X → Word} {n i : X → ℕ} {a : X → ℤ}

theorem Short.chooseResidues (hn : Short s n) (hi : Short s i) :
    Residues s (fun x => ((n x).choose (i x) : ℤ)) := by
  intro Y u x m hx hm hp
  exact ((hn.lift x hx).chooseRem (hi.lift x hx) hm hp).change fun _ => (reduced_nat _ _).symm

theorem Residues.term (ha : Residues s a) (hn : Short s n) (hi : Short s i) :
    Short s (fun x => residueTerm (n x) (a x) (i x)) := by
  have neg : Residues s (fun _ => -1) := Residues.const s (-1)
  have power : Residues s (fun x => (-1:ℤ)^i x) := neg.pow hi
  have weight : Residues s (fun x => (-1:ℤ)^i x * a x) := power.mul ha
  have hc : Residues s (fun x => ((n x).choose (i x) : ℤ)) := hn.chooseResidues hi
  exact (weight.mul (b:=fun x => ((n x).choose (i x) : ℤ)) hc) id (Space.id s) (hn.succ.add hi) (by intro x; omega)

theorem Residues.fractions (ha : Residues s a) (hn : Short s n) :
    Family s (fun x j => residueTerm (n x) (a x) j * 2^(4*n x+6) / (n x+1+j)) := by
  intro Y u x j i hx hj hi
  have k := hn.lift x hx
  have w := ((Short.const u 4).mul k).add (Short.const u 6)
  have small (y : Y) : residueTerm (n (x y)) (a (x y)) (j y) < n (x y)+1+j y :=
    reduced_lt _ (by omega)
  exact (Residues.term (s:=u) (a:=a ∘ x) (ha.lift x hx) k hj).fraction (k.succ.add hj) w small id (Space.id u) hi

theorem Residues.sign_sum (ha : Residues s a) (hn : Short s n) :
    Readable s (fun x => signSum (n x) (a x)) :=
  Family.sum (s:=s) (f:=fun x j => residueTerm (n x) (a x) j * 2^(4*n x+6) / (n x+1+j)) (ha.fractions hn) hn.succ

theorem Residues.sign (ha : Residues s a) (hn : Short s n)
    (bd : ∀ x, (a x).natAbs < 2^(n x)) :
    Space s (fun x => [decide (a x < 0)]) := by
  have k := hn.succ.succ
  have i := ((Short.const s 4).mul k).add (Short.const s 5)
  apply (ha.sign_sum k id (Space.id s) i).as_bit.change
  intro x
  simp only [List.cons.injEq,and_true]
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  apply sign_digit
  simp only [id_eq]
  rw [pow_succ,pow_succ]
  have := bd x
  omega

theorem sign_pspace {z : Word → ℤ} {w : Word → ℕ} (hz : Residues id z)
    (hw : Short id w) (bd : ∀ x, (z x).natAbs < 2^(w x)) :
    TapeSpace.InPSPACE (fun x => z x < 0) :=
  (language_iff _).mpr ⟨_,hz.sign hw bd,fun _ => decide_eq_true_iff.symm⟩

#print axioms Short.chooseResidues
#print axioms Residues.sign_sum
#print axioms Residues.sign
#print axioms sign_pspace
end Bridge.Workspace
