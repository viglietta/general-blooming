import GridIndexedTime

namespace PairedInteger
open Complexity ConvexUnfolding
open FiniteDrawing.Compile.Serial (Computes)
open Bridge.Emit (ones)

variable {X : Type} {s : X → Word} {n m u v : X → ℕ}

theorem Tally.when_lt (a : Tally s n) (b : Tally s m) (t : Tally s u) (f : Tally s v) :
    Tally s (fun x => if n x < m x then u x else v x) := by
  apply ((a.asRat.lt b.asRat).choose t f).change
  intro x
  simp only [List.headD_cons,decide_eq_true_eq,Nat.cast_lt,apply_ite ones]

theorem Tally.prefix_eq (n m : ℕ) :
    (List.finRange n).flatMap (fun i => if i.val < m then [true] else []) = ones (min n m) := by
  have h : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem <;> simp
  suffices (List.range n).flatMap (fun i => if i < m then [true] else []) = ones (min n m) by
    rw [← h,List.flatMap_map] at this
    exact this
  clear h
  induction n with
  | zero => simp [ones]
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,ih,List.flatMap_singleton]
    split
    · rw [show min (n+1) m = min n m + 1 by omega]
      simp [ones,List.replicate_add]
    rw [show min (n+1) m = min n m by omega,List.append_nil]

theorem Tally.prefix (a : Tally s n) (l : ∀ x, m x ≤ n x)
    (p : Computes (Computes.extend s (Computes.num (n:=n)))
      (fun y => if y.2.val < m y.1 then [true] else [])) : Tally s m := by
  apply (Computes.many (fun x i => if i.val < m x then [true] else []) a.range p).change
  intro x
  rw [prefix_eq,min_eq_right (l x)]

theorem Tally.minus (a : Tally s n) (b : Tally s m) : Tally s (fun x => n x - m x) := by
  apply a.prefix (fun _ => Nat.sub_le ..)
  let idx := Computes.num (n:=n)
  let c := Computes.extend s idx
  have i : Tally c (fun y => y.2.val) := Computes.inner s idx
  apply ((((i.add (b.weaken idx)).asRat).lt (a.asRat.weaken idx)).choose
    (Computes.const _ [true]) (Computes.const _ [])).change
  intro y
  simp only [List.headD_cons,decide_eq_true_eq,Nat.cast_lt]
  split_ifs <;> first | rfl | omega

theorem Tally.half (a : Tally s n) : Tally s (fun x => n x / 2) := by
  apply a.prefix (fun _ => Nat.div_le_self ..)
  let idx := Computes.num (n:=n)
  let c := Computes.extend s idx
  have i : Tally c (fun y => y.2.val) := Computes.inner s idx
  have j := (i.add i).add (Tally.const c 1)
  apply ((j.asRat.lt (a.asRat.weaken idx)).choose (Computes.const _ [true]) (Computes.const _ [])).change
  intro y
  simp only [List.headD_cons,decide_eq_true_eq,Nat.cast_lt]
  split_ifs <;> first | rfl | omega

theorem Tally.even (a : Tally s n) (t : Tally s u) (f : Tally s v) :
    Tally s (fun x => if n x % 2 = 0 then u x else v x) := by
  apply (a.test (a.half.add a.half) t f).change
  intro x
  dsimp only
  split_ifs <;> first | rfl | omega

#print axioms Tally.minus
#print axioms Tally.even
end PairedInteger
