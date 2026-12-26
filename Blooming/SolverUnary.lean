import SolverShortSize

namespace Bridge.Workspace
open Complexity ConvexUnfolding GateInit SectionE.RegisteredPairMaps
open Emit (ones ones_length)
open FiniteDrawing.Compile (unary_product)
open FiniteDrawing.Compile.Indexed (ones_add)

variable {X : Type} {s w : X → Word} {n m : X → ℕ}

theorem Space.unaryLength (h : Space s w) :
    Space s (fun x => ones (w x).length) := h.map (repeat_poly true polyTime_id)

theorem Space.unaryAdd (a : Space s (fun x => ones (n x))) (b : Space s (fun x => ones (m x))) :
    Space s (fun x => ones (n x + m x)) :=
  (a.cat b).change fun _ => ones_add _ _

theorem Space.unaryMul (a : Space s (fun x => ones (n x))) (b : Space s (fun x => ones (m x))) :
    Space s (fun x => ones (n x * m x)) := by
  have first : PolyTime (fun z => ones (firstWord z).length) :=
    repeat_poly true firstWord_polyTime
  have second : PolyTime (fun z => ones (secondWord z).length) :=
    repeat_poly true secondWord_polyTime
  apply ((a.pair b).map (unary_product first second)).change
  intro x
  rw [firstWord_pair,secondWord_pair,ones_length,ones_length]

theorem Space.unaryConst (s : X → Word) (k : ℕ) : Space s (fun _ => ones k) :=
  .poly (const_poly _)

theorem Space.unarySucc (h : Space s (fun x => ones (n x))) :
    Space s (fun x => ones (n x + 1)) := h.unaryAdd (.unaryConst s 1)

theorem Space.unaryPow (h : Space s (fun x => ones (n x))) (k : ℕ) :
    Space s (fun x => ones (n x ^ k)) := by
  induction k with
  | zero => exact (Space.unaryConst s 1).change fun _ => by rw [pow_zero]
  | succ k ih => exact (ih.unaryMul h).change fun _ => by rw [pow_succ]

theorem Short.wordLength (h : Space s w) : Short s (fun x => (w x).length) :=
  ⟨_,h.map (len_poly polyTime_id polyTime_id),fun _ => counter_value Nat.lt_two_pow_self⟩

theorem Short.ofUnary (h : Space s (fun x => ones (n x))) : Short s n :=
  (wordLength h).change fun _ => ones_length _

#print axioms Space.unaryAdd
#print axioms Space.unaryMul
#print axioms Space.unaryPow
#print axioms Short.ofUnary
end Bridge.Workspace
