import SolverShellShiftCount
import SourceTableParse

namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Bridge.SourceSpace
open Complexity ConvexUnfolding Bridge.GateInit Bridge.Emit
open SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList encodeList_length pairWords_ne_nil
  dropWord dropWord_polyTime dropWord_spec)
open SectionF.RegisteredIteration
open FiniteDrawing.Compile.Serial (Computes)
noncomputable section
namespace Balanced

variable {A : Type} (m : A → A → A) (c : A → Word)

def pairs : List A → List A
  | [] => []
  | [a] => [a]
  | a::b::l => m a b :: pairs l

def pack (l : List A) := encodeList (l.map c)

variable (u : Word → Word)
def emit (w : Word) :=
  if w = [] then []
  else if secondWord w = [] then w
  else pairWords (u (pairWords (firstWord w) (firstWord (secondWord w)))) []

theorem emit_poly (h : PolyTime u) : PolyTime (emit u) := by
  have t := sp polyTime_id
  refine polyTime_congr (fun w => ?_) (branch (eq_poly polyTime_id (const_poly []))
    (const_poly []) (branch (eq_poly t (const_poly [])) polyTime_id
      (pair_poly (h.comp (pair_poly (fp polyTime_id) (fp t))) (const_poly []))))
  simp only [emit,decide_eq_true_eq,Function.comp_apply]

theorem scan (eq : ∀ a b, u (pairWords (c a) (c b)) = c (m a b))
    (k : ℕ) (l : List A) (le : l.length ≤ k) :
    ((List.range k).flatMap fun i => emit u (pack c (l.drop (i+i)))) = pack c (pairs m l) := by
  induction k generalizing l with
  | zero =>
    have t := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero le)
    subst l
    rfl
  | succ k ih =>
    rw [List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    cases l with
    | nil => simp [pack,emit,encodeList,pairs]
    | cons a l =>
      cases l with
      | nil =>
        simp [show ∀ i : ℕ, i.succ+i.succ = (i+i)+2 from fun i => by omega,
          show ∀ i : ℕ, (i+i)+2 = ((i+i)+1)+1 from fun _ => rfl,
          List.drop_succ_cons,emit,pack,pairs,encodeList,pairWords_ne_nil]
      | cons b l =>
        have ll : l.length ≤ k := by simp only [List.length_cons] at le; omega
        simp only [show ∀ i : ℕ, i.succ+i.succ = ((i+i)+1)+1 from fun i => by omega,
          List.drop_succ_cons,List.drop_zero,Nat.zero_add]
        rw [ih l ll]
        simp [pairs,emit,pack,encodeList,pairWords_ne_nil,eq]
        simp [pairWords,List.append_assoc]

#print axioms scan
end Balanced
end
end FreeNet.Distributed.Twelve.ShellScale.Code
