import SolverTermGate
import SolverParse

namespace Bridge.Workspace.ReadTerm
open LeanCanny LeanCanny.ETR Complexity

variable {X : Type} {s : X → Word} {p : X → Term}
    (h : Space s (fun x => (p x).toData.toBits))
include h

theorem tag_space : Short s (fun x => tag (p x)) := by
  apply (h.childData 0).dataLength.change
  intro x
  cases p x <;> simp [tag,Term.toData,Codec.unary,Data.asList]

theorem index_space : Short s (fun x => index (p x)) :=
  (h.childData 1).dataLength

theorem arg_space (b : Bool) : Space s (fun x => (arg b (p x)).toData.toBits) := by
  apply (((tag_space h).lt_bit (Short.const s 2)).cond h (h.childData (if b then 2 else 1))).change
  intro x
  cases b <;> cases p x <;> simp [arg,tag,Term.toData,Data.asList]

#print axioms arg_space
end Bridge.Workspace.ReadTerm
