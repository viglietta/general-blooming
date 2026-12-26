import StripSocketInterval

noncomputable section
namespace PairedInteger.Strip.Socket
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.EffectivePlane (Plane)
open SaddleMount.Strip (value value_smul)
open Complexity ConvexUnfolding
open FiniteDrawing.Compile.Serial (Computes)
open FiniteDrawing.Binary (pack)
open scoped Classical
set_option maxHeartbeats 230000
set_option synthInstance.maxSize 512

variable {m i : ℕ} {a : Plane}

def lastMiss (p : Fin m → Bool) (i : ℕ) (h : i ≤ m) :=
  (List.ofFn fun b : Fin i => if p (b.castLE h) then 0 else b.val+1).foldl max 0

theorem max_bound (l : List ℕ) (h : ∀ a ∈ l, a ≤ i) {b : ℕ} (z : b ≤ i) :
    l.foldl max b ≤ i := by
  induction l generalizing b with
  | nil => exact z
  | cons a l ih =>
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      (max_le z (h a (List.mem_cons_self ..)))

theorem start_bound (p : Fin m → Bool) (i : ℕ) (h : i ≤ m) : lastMiss p i h ≤ i := by
  apply max_bound _ _ (Nat.zero_le _)
  intro a v
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp v
  split
  · exact Nat.zero_le _
  · exact j.isLt

theorem last_step (p : Fin m → Bool) (h : i < m) :
    lastMiss p (i+1) h = if p ⟨i,h⟩ then lastMiss p i h.le else i+1 := by
  have t : lastMiss p i h.le ≤ i+1 := (start_bound _ _ _).trans (Nat.le_succ i)
  rw [lastMiss,List.ofFn_succ',List.concat_eq_append,List.foldl_append]
  change max (lastMiss p i h.le) (if p ⟨i,h⟩ then 0 else i+1) = _
  split
  · exact max_eq_left (Nat.zero_le _)
  · exact max_eq_right t

variable {X : Type} {s : X → Word} {n : X → ℕ} {p : ∀ x, Fin (n x) → Bool}
  {d : X → ℕ} {h : ∀ x, d x ≤ n x}

theorem last_cost (c : Tally s d)
    (g : Computes (Computes.extend s (Computes.num (n:=d)))
      (fun y => [p y.1 (y.2.castLE (h y.1))])) :
    Tally s (fun x => lastMiss (p x) (d x) (h x)) := by
  let idx := Computes.num (n:=d)
  let ctx := Computes.extend s idx
  let w := fun x (b : Fin (d x)) => if p x (b.castLE (h x)) then 0 else b.val+1
  have q : Tally ctx (fun y => y.2.val) := Computes.inner s idx
  have v : Tally ctx (fun y => w y.1 y.2) := by
    apply (g.choose (Tally.const ctx 0) (q.add (Tally.const ctx 1))).change
    intro y
    simp [List.headD,w,apply_ite Bridge.Emit.ones];rfl
  have e := packedRange (code:=Bridge.Emit.ones) c w v
  simp only [PathList.range_eq] at e
  let src := fun y : ℕ × ℕ => pairWords (Bridge.Emit.ones y.1) (Bridge.Emit.ones y.2)
  have l : Tally src Prod.fst := (Computes.source src).fst
  have r : Tally src Prod.snd := (Computes.source src).snd
  have u : Tally src (fun y => max y.1 y.2) := by
    apply (Count.branch (Count.lt l r) r l).change
    intro y
    dsimp only
    rw [max_def]
    split_ifs <;> congr 1 <;> omega
  refine fold_time (f:=Bridge.Emit.ones) (g:=Bridge.Emit.ones)
    (u:=max) (a:=fun _ => 0) (l:=fun x => List.ofFn (w x)) u (Tally.const s 0) e c ?_
  intro x j k a
  rw [Bridge.Emit.ones_length]
  apply max_bound _ _ (Nat.zero_le _)
  intro b hb
  have t : b ∈ List.ofFn (w x) := by rw [a];exact List.mem_append_left k hb
  obtain ⟨q,rfl⟩ := List.mem_ofFn.mp t
  unfold w
  split
  · exact Nat.zero_le _
  · exact q.isLt

#print axioms last_cost
end PairedInteger.Strip.Socket
end
