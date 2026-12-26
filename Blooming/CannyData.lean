import Aesop.BuiltinRules
import Mathlib.Data.Nat.Notation
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Finiteness.Attr
import Mathlib.Tactic.Push
import Mathlib.Tactic.ToAdditive
import Mathlib.Tactic.ToDual

private def sourceAttribution : String :=
  "Copyright (c) 2026 Christian Reitwiessner. All rights reserved. Released under Apache 2.0 license as described in the file licenses/CannyLICENSE. Authors: Christian Reitwiessner Modified for continuous blooming from LeanCanny/Encoding/Data.lean at 970f28a5ecefc1327402ade16c068aa4b1b2c183. See licenses/CannyNotice.md for changes."

namespace LeanCanny

inductive Data where
  | l : List Data → Data
deriving Repr

mutual

  def Data.decEq : ∀ (a b : Data), Decidable (a = b)
    | .l xs, .l ys =>
      match Data.listDecEq xs ys with
      | isTrue h => isTrue (congrArg Data.l h)
      | isFalse h => isFalse fun heq => h (Data.l.inj heq)

  def Data.listDecEq : ∀ (xs ys : List Data), Decidable (xs = ys)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (by simp)
    | _ :: _, [] => isFalse (by simp)
    | x :: xs, y :: ys =>
      match Data.decEq x y, Data.listDecEq xs ys with
      | isTrue hxy, isTrue hxys => isTrue (congrArg₂ List.cons hxy hxys)
      | isFalse hxy, _ => isFalse fun h => hxy (List.cons.inj h).1
      | _, isFalse hxys => isFalse fun h => hxys (List.cons.inj h).2
end

instance : DecidableEq Data := Data.decEq
instance : BEq Data := inferInstance
instance : LawfulBEq Data := inferInstance

abbrev Data.empty := Data.l []

@[scoped grind =]
def Data.asList
  | Data.l xs => xs

@[scoped grind =]
lemma Data.asList_empty : Data.empty.asList = [] := by rfl

@[simp, scoped grind =]
lemma Data.asList_l (d : Data) : Data.l d.asList = d := by simp [Data.asList]; grind

@[simp, scoped grind =]
lemma Data.l_asList (xs : List Data) : (Data.l xs).asList = xs := by simp [Data.asList]

def Data.size : Data → ℕ
  | Data.l xs => 2 + (xs.map Data.size |>.sum)

@[simp]
lemma Data.size_pos {d : Data} : 0 < d.size := by
  obtain ⟨xs⟩ := d
  grind [Data.size]

@[deprecated Data.size_pos (since := "2026-09-25")]
lemma Data.size_le {d : Data} : 0 < d.size := Data.size_pos

@[simp, scoped grind =]
lemma Data.size_empty : Data.empty.size = 2 := by simp [Data.empty, Data.size]

@[simp, scoped grind =]
lemma Data.cons_size {h : Data} {t : List Data} :
    (Data.l (h :: t)).size = h.size + (Data.l t).size := by
  simp [Data.size]
  grind

lemma Data.size_lt_of_mem {c : Data} {xs : List Data} (hc : c ∈ xs) :
    c.size < (Data.l xs).size := by
  induction xs with
  | nil => simp at hc
  | cons a as ih =>
    rw [Data.cons_size]
    rcases List.mem_cons.1 hc with h | h
    · subst h; have := @Data.size_pos (Data.l as); omega
    · have := ih h; omega

@[elab_as_elim]
def Data.recL {motive : Data → Sort*}
    (nil : motive (Data.l []))
    (cons : ∀ (x : Data) (xs : List Data),
      motive x → motive (Data.l xs) → motive (Data.l (x :: xs))) :
    ∀ d, motive d
  | .l [] => nil
  | .l (x :: xs) =>
      cons x xs (Data.recL nil cons x) (Data.recL nil cons (.l xs))

@[elab_as_elim]
theorem Data.inductionL {motive : Data → Prop}
    (nil : motive (Data.l []))
    (cons : ∀ (x : Data) (xs : List Data),
      motive x → motive (Data.l xs) → motive (Data.l (x :: xs)))
    (d : Data) : motive d :=
  Data.recL nil cons d

@[elab_as_elim]
theorem Data.inductionChildren {motive : Data → Prop}
    (node : ∀ xs, (∀ c ∈ xs, motive c) → motive (.l xs)) (d : Data) : motive d := by
  refine Data.rec (motive_2 := fun xs => ∀ c ∈ xs, motive c) node (by simp) ?_ d
  intro x xs hx hxs c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact hx
  · exact hxs c hc

def Data.toBits : Data → List Bool
  | Data.l xs => false :: ((xs.map Data.toBits).flatten ++ [true])

lemma Data.toBits_l (xs : List Data) :
    (Data.l xs).toBits = false :: ((xs.map Data.toBits).flatten ++ [true]) := by
  rw [Data.toBits]

@[simp]
lemma Data.length_toBits (d : Data) : d.toBits.length = d.size := by
  induction d using Data.inductionL with
  | nil => simp [Data.toBits]
  | cons x xs ihx ihxs =>
    simp only [Data.toBits, Data.size, List.map_cons, List.flatten_cons, List.length_cons,
      List.length_append, List.length_flatten, List.map_map] at *
    grind

def Data.fromBitsStep : Option (List (List Data)) → Bool → Option (List (List Data))
  | none, _ => none
  | some stack, false => some ([] :: stack)
  | some stack, true =>
    match stack with
    | kids :: parent :: rest => some ((parent ++ [Data.l kids]) :: rest)
    | _ => none

def Data.fromBits (bits : List Bool) : Option Data :=
  match bits.foldl Data.fromBitsStep (some [[]]) with
  | some [[d]] => some d
  | _ => none

theorem Data.foldl_fromBitsStep_toBits :
    ∀ (d : Data) (top : List Data) (rest : List (List Data)),
      d.toBits.foldl Data.fromBitsStep (some (top :: rest)) = some ((top ++ [d]) :: rest) := by
  intro d top rest
  induction d using Data.inductionChildren generalizing top rest with
  | node xs ih =>
    have children : ∀ (ys : List Data) (cur : List Data) (rest : List (List Data)),
        (∀ c ∈ ys, ∀ top rest,
          c.toBits.foldl Data.fromBitsStep (some (top :: rest)) = some ((top ++ [c]) :: rest)) →
        (ys.map Data.toBits).flatten.foldl Data.fromBitsStep (some (cur :: rest))
          = some ((cur ++ ys) :: rest) := by
      intro ys
      induction ys with
      | nil => intro cur rest _; simp
      | cons c cs ihcs =>
        intro cur rest hchildren
        simp only [List.map_cons, List.flatten_cons, List.foldl_append]
        rw [hchildren c (List.mem_cons_self ..) cur rest,
          ihcs (cur ++ [c]) rest (fun c' hc' => hchildren c' (List.mem_cons_of_mem c hc'))]
        simp
    rw [Data.toBits_l]
    simp only [List.foldl_cons, List.foldl_append, Data.fromBitsStep]
    rw [children xs [] (top :: rest) ih]
    simp

@[simp]
theorem Data.fromBits_toBits (d : Data) : Data.fromBits d.toBits = some d := by
  simp only [Data.fromBits, Data.foldl_fromBitsStep_toBits, List.nil_append]

theorem Data.toBits_injective : Function.Injective Data.toBits := by
  intro a b h
  have := Data.fromBits_toBits a
  rw [h, Data.fromBits_toBits b] at this
  exact Option.some.inj this.symm

end LeanCanny
