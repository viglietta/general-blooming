import SolverProductBounds

namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity ConvexUnfolding Bridge.GateInit Bridge.Emit
open SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList encodeList_length pairWords_ne_nil
  dropWord dropWord_polyTime dropWord_spec)
open SectionF.RegisteredIteration
open FiniteDrawing.Compile.Serial (Computes)
noncomputable section
namespace Balanced

variable {A V : Type} (m : A → A → A) (f : V → A → V)

def shrink : ℕ → List A → List A
  | 0,l => l
  | k+1,l => shrink k (pairs m l)

theorem fixed (k : ℕ) (l : List A) (le : l.length ≤ 1) : shrink m k l = l := by
  have h : pairs m l = l := by
    match l with
    | [] => rfl
    | [_] => rfl
    | _::_::_ => simp at le
  induction k with
  | zero => rfl
  | succ k ih => rw [shrink,h,ih]

theorem single (k : ℕ) (l : List A) (h : l.length ≤ k) : (shrink m k l).length ≤ 1 := by
  induction k generalizing l with
  | zero => exact h.trans (by decide)
  | succ k ih =>
    by_cases t : l.length ≤ 1
    · rw [fixed _ _ _ t]; exact t
    rw [shrink]
    exact ih _ (Nat.le_of_lt_succ ((shorter _ _ (by omega)).1.trans_le h))

variable {m f}

theorem folded (merge : ∀ v a b, f v (m a b) = f (f v a) b) (l : List A) (v : V) :
    (pairs m l).foldl f v = l.foldl f v := by
  induction l using pairs.induct generalizing v with
  | case1 => rfl
  | case2 => rfl
  | case3 a b l ih => rw [pairs,List.foldl_cons,ih,merge,List.foldl_cons,List.foldl_cons]

theorem action (merge : ∀ v a b, f v (m a b) = f (f v a) b) (one : A)
    (id : ∀ v, f v one = v) (l : List A) (v : V) :
    f v ((shrink m l.length l).headD one) = l.foldl f v := by
  have run (k : ℕ) (t : List A) : (shrink m k t).foldl f v = t.foldl f v := by
    induction k generalizing t with
    | zero => rfl
    | succ k ih => rw [shrink,ih,folded merge]
  refine Eq.trans ?_ (run l.length l)
  have bound := single m l.length l le_rfl
  generalize shrink m l.length l = r at *
  match r with
  | [] => exact id _
  | [_] => rfl
  | _::_::_ => simp at bound

#print axioms action
end Balanced
end
end FreeNet.Distributed.Twelve.ShellScale.Code
