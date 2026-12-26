import ClearList
import ConvexUnfolding.Nets.Registered.Budgeted
namespace PairedInteger
open Complexity ConvexUnfolding Bridge.GateInit FiniteDrawing.Binary
open Bridge.Emit (ones)
open FiniteDrawing.Compile.Serial (Computes)
open SectionF.RegisteredIteration SectionF.RegisteredListFold
open SectionI.Reg (budgetedW budgetedW_spec budgetedW_polyTime)
open SectionE.RegisteredPairMaps

variable {X A B : Type} {s : X → Word} {p q : X → ℕ}
abbrev Tally (s : X → Word) (p : X → ℕ) := Computes s (fun x => ones (p x))

theorem Tally.length {f : X → Word} (h : Computes s f) : Tally s (fun x => (f x).length) := by
  apply (h.map (map_poly (fun _ => true) polyTime_id)).change
  intro x
  simp [ones,List.map_const']

theorem Tally.const (s : X → Word) (n : ℕ) : Tally s (fun _ => n) := Computes.const _ _

theorem Tally.add (h : Tally s p) (k : Tally s q) : Tally s (fun x => p x + q x) := by
  apply (h.cat k).change
  intro x
  simp only [ones,List.replicate_add]

theorem Tally.mul (h : Tally s p) (k : Tally s q) : Tally s (fun x => p x * q x) := by
  apply (Computes.many (fun x (_ : Fin (p x)) => ones (q x)) h.range
    (k.weaken (Computes.num (n:=p)))).change
  intro x
  suffices ∀ l : List (Fin (p x)), l.flatMap (fun _ => ones (q x)) = ones (l.length * q x) by
    simpa using this (List.finRange _)
  intro l
  induction l with
  | nil => simp [ones]
  | cons a l ih =>
    rw [List.flatMap_cons,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
    simp only [ones,List.replicate_add]

def state (f : A → Word) (g : B → Word) (a : A) (l : List B) := pairWords (f a) (pack g l)
variable {f : A → Word} {g : B → Word} {u : A → B → A} {v : Word → Word}
variable (ok : ∀ a b, v (pairWords (f a) (g b)) = f (u a b))

include ok in
theorem cut_step (l : List B) (a : A) (n : ℕ) :
    ∃ j k, l = j ++ k ∧
      iter (step v) n (state f g a l) = state f g (j.foldl u a) k := by
  induction n with
  | zero => exact ⟨[],l,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨j,k,eq,r⟩ := ih
    rw [iter_succ_outer,r]
    cases k with
    | nil => exact ⟨j,[],eq,step_nil _ _⟩
    | cons b bs =>
      refine ⟨j++[b],bs,by simp [eq],?_⟩
      rw [List.foldl_append]
      change step v (pairWords (f _) (pairWords (g b) (pack g bs))) =
        pairWords (f (u _ b)) (pack g bs)
      rw [step_cons,ok]

include ok in
theorem fold_correct (l : List B) (a : A) (b : ℕ)
    (bound : ∀ j k, l = j ++ k → (f (j.foldl u a)).length ≤ b) :
    firstWord (budgetedW (step v)
      (pairWords (pairWords (ones (2*b+1+(pack g l).length)) (state f g a l)) (pack g l))) =
    f (l.foldl u a) := by
  rw [budgetedW_spec]
  · have e := iter_fold v (pack g l).length (l.map g) (f a) (encodeList_length _)
    unfold pack at e
    rw [state,pack,e,firstWord_pair]
    clear bound e
    induction l generalizing a with
    | nil => rfl
    | cons b l ih =>
      rw [List.map_cons,List.foldl_cons,List.foldl_cons,ok,ih]
  · intro n _
    rw [← iter_succ_outer (step v)]
    obtain ⟨j,k,h,d⟩ := cut_step ok l a (n+1)
    rw [d,state,Complexity.pairWords_length,Bridge.Emit.ones_length]
    have z := bound j k h
    rw [h,pack,pack,List.map_append,concat,List.length_append]
    omega

theorem fold_time {a : X → A} {l : X → List B} {b : X → ℕ}
    (one : Computes (fun y : A × B => pairWords (f y.1) (g y.2))
      (fun y => f (u y.1 y.2)))
    (base : Computes s (fun x => f (a x))) (items : Computes s (fun x => pack g (l x)))
    (cost : Tally s b)
    (limit : ∀ x j k, l x = j ++ k → (f (j.foldl u (a x))).length ≤ b x) :
    Computes s (fun x => f ((l x).foldl u (a x))) := by
  obtain ⟨v,h,k⟩ := one
  have t := ((Tally.const s 2).mul cost |>.add (Tally.const s 1)).add (Tally.length items)
  have r := (t.pair (base.pair items)).pair items
  apply ((r.map (budgetedW_polyTime (step v) (step_polyTime v h))).map firstWord_polyTime).change
  intro x
  exact fold_correct (v:=v) (fun a b => k (a,b)) (l x) (a x) (b x) (limit x)

#print axioms fold_time
end PairedInteger
