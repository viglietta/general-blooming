import SolverDerivativeSize
import SolverWalkProduct

namespace Bridge.Workspace.ReadTerm
open LeanCanny LeanCanny.ETR Codec

def tag : Term → ℕ
  | .const _ => 0
  | .var _ => 1
  | .add _ _ => 2
  | .mul _ _ => 3

def arg (b : Bool) : Term → Term
  | .add p q | .mul p q => if b then q else p
  | p => p

def index (p : Term) := (p.toData.asList[1]?.getD Data.empty).asList.length

@[simp] theorem index_var (i : ℕ) : index (.var i) = i := by
  simp [index,Term.toData,unary,Data.asList]

def Ready (t : Term) (n : ℕ) := tag t < 2 ∨ t.toData.size ≤ n

theorem arg_size (b : Bool) (t : Term) : (arg b t).toData.size ≤ t.toData.size := by
  cases b <;> cases t <;> simp [arg,Term.toData,Data.cons_size,Data.size_empty] <;> omega

theorem ready_arg (b : Bool) (t : Term) {n : ℕ} (h : Ready t (n+1)) :
    Ready (arg b t) n := by
  cases b <;> cases t <;> simp [Ready,tag,arg,Term.toData,Data.cons_size,Data.size_empty] at * <;>
    omega

#print axioms ready_arg
end Bridge.Workspace.ReadTerm
