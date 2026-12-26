import SolverDiffCore
import SolverTermRead
import SolverJet

namespace Bridge.Workspace
open Complexity LeanCanny.ETR FiniteDrawing.FiniteZero
open ReadTerm ReadTerm.Compiler

theorem Space.diffTerm {X : Type} {s : X → Word} {p : X → Term} {i : X → ℕ}
    (h : Space s (fun x => (p x).toData.toBits)) (hi : Short s i) :
    Space s (fun x => (Diff.term (i x) (p x)).toData.toBits) := by
  have ht : Space bits (fun p : Term => p.toData.toBits) := Space.id bits
  have a := @tag_space Term bits (fun p => p) ht
  have b := @index_space Term bits (fun p => p) ht
  have c := @arg_space Term bits (fun p => p) ht
  exact diff_core (p:=p) a b c h hi

#print axioms Space.diffTerm

namespace Jet

theorem eval_int (z : ℕ → ℤ) (i : ℕ) (p : Term) :
    (eval z i p).1 = p.eval z ∧ (eval z i p).2 = (Diff.term i p).eval z := by
  induction p with
  | const a => simp [eval,Diff.term,Term.eval]
  | var j => simp [eval,Diff.term,Term.eval]
  | add p q a b => simp [eval,add,Diff.term,Term.eval,a.1,a.2,b.1,b.2]
  | mul p q a b => simp [eval,mul,Diff.term,Term.eval,a.1,a.2,b.1,b.2]

theorem snd_space
    (run : ∀ {X : Type} {s : X → Word} {p : X → Term} {z : X → ℕ → ℤ},
      Space s (fun x => (p x).toData.toBits) → IntFamily s z →
        ExactInt s (fun x => (p x).eval (z x)))
    {X : Type} {s : X → Word} {p : X → Term} {z : X → ℕ → ℤ} {i : X → ℕ}
    (h : Space s (fun x => (p x).toData.toBits)) (hz : IntFamily s z) (hi : Short s i) :
    ExactInt s (fun x => (eval (z x) (i x) (p x)).2) :=
  (run (p:=fun x => Diff.term (i x) (p x)) (h.diffTerm hi) hz).change fun x =>
    (eval_int (z x) (i x) (p x)).2.symm

#print axioms eval_int
#print axioms snd_space
end Jet
end Bridge.Workspace
