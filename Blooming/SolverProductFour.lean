import SolverShellShiftVector

namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity ConvexUnfolding Bridge.GateInit Bridge.Emit
open SectionE.RegisteredPairMaps
open FiniteDrawing.Compile.Serial (Computes)
open Physical
noncomputable section
namespace Balanced

abbrev Four (A : Type) := Fin 4 → A
variable {A X : Type} (c : A → Word) {s : X → Word} {v : X → Four A}
def four (v : Four A) := pairWords (c (v 0))
  (pairWords (c (v 1)) (pairWords (c (v 2)) (c (v 3))))

theorem cases_four (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega

theorem four_time : Computes s (fun x => four c (v x)) ↔
    ∀ i, Computes s (fun x => c (v x i)) := by
  constructor
  · intro h i
    unfold four at h
    rcases cases_four i with rfl|rfl|rfl|rfl
    · exact h.fst
    · exact h.snd.fst
    · exact h.snd.snd.fst
    · exact h.snd.snd.snd
  · intro h
    exact (h 0).pair ((h 1).pair ((h 2).pair (h 3)))

theorem entry_le (v : Four A) (i : Fin 4) : (c (v i)).length ≤ (four c v).length := by
  simp only [four,pairWords_length]
  rcases cases_four i with rfl|rfl|rfl|rfl <;> omega

theorem four_le (v : Four A) {b : ℕ} (h : ∀ i, (c (v i)).length ≤ b) :
    (four c v).length ≤ 7*b + 3 := by
  simp only [four,pairWords_length]
  have a := h 0
  have e := h 1
  have d := h 2
  have f := h 3
  omega

def add := Formula.node (false,false,false)
def mul := Formula.node (false,true,false)
def nilF := Formula.literal false [] []

theorem node_time {p q : X → Formula} (o : Op)
    (a : Computes s (fun x => (p x).code)) (b : Computes s (fun x => (q x).code)) :
    Computes s (fun x => (Formula.node o (p x) (q x)).code) :=
  (Computes.const s [true,o.1,o.2.1,o.2.2]).cat (a.pair b)

theorem node_size (o : Op) (p q : Formula) :
    (Formula.node o p q).code.length = 2*p.code.length + q.code.length + 5 := by
  simp only [Formula.code,List.length_cons,pairWords_length]
  omega

#print axioms four_time
#print axioms node_size
end Balanced
end
end FreeNet.Distributed.Twelve.ShellScale.Code
