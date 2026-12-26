import SolverLabels
import SolverIteration

namespace Bridge.Workspace
open Complexity ConvexUnfolding GateInit SectionE.RegisteredPairMaps
open Controller (value)

def Short {X : Type} (s : X → Word) (f : X → ℕ) :=
  ∃ w : X → Word, Space s w ∧ ∀ x, value (w x) = f x

namespace Short
variable {X Y : Type} {s : X → Word} {t : Y → Word} {f g : X → ℕ}

theorem ofWord {w : X → Word} (a : Space s w) : Short s (fun x => value (w x)) :=
  ⟨w,a,fun _ => rfl⟩

theorem const (s : X → Word) (n : ℕ) : Short s (fun _ => n) :=
  ⟨_, Space.poly (const_poly (counter n n)), fun _ => counter_value Nat.lt_two_pow_self⟩

theorem change (a : Short s f) (h : ∀ x, f x = g x) : Short s g := (funext h) ▸ a

theorem pull (a : Short s f) (w : Y → X) : Short (fun y => s (w y)) (fun y => f (w y)) := by
  obtain ⟨_,h,e⟩ := a
  exact ⟨_,h.pull w,fun y => e (w y)⟩

theorem lift (a : Short s f) (w : Y → X) (b : Space t (fun y => s (w y))) :
    Short t (fun y => f (w y)) := by
  obtain ⟨_,h,e⟩ := a
  exact ⟨_,h.lift w b,fun y => e (w y)⟩

theorem half (a : Short s f) : Short s (fun x => f x / 2) := by
  obtain ⟨w,h,e⟩ := a
  refine ⟨_,h.map (Emit.tail_poly polyTime_id),fun x => ?_⟩
  dsimp only
  rw [← e]
  cases w x with
  | nil => rfl
  | cons b v =>
    rw [value,List.tail_cons]
    have := b.toNat_le
    omega

theorem mod (a : Short s f) : Short s (fun x => f x % 2) := by
  obtain ⟨w,h,e⟩ := a
  refine ⟨_,h.map (Emit.head_poly polyTime_id),fun x => ?_⟩
  dsimp only
  rw [← e]
  cases w x with
  | nil => rfl
  | cons b v =>
    cases b <;> simp [List.headD,value]

theorem down {w u : X → Word} (a : Space s w) (b : Space s u) :
    Space s (fun x => decrement^[value (u x)] (w x)) := by
  obtain ⟨c,k,h⟩ := a.length
  exact Space.iterate (s := fun z => z) w decrement u a (Space.poly decrement_poly) b
    (PolynomialBound.power c k) (fun x i _ => (Countdown.width _ i).le.trans (h x))

theorem sub (a : Short s f) (b : Short s g) : Short s (fun x => f x - g x) := by
  obtain ⟨_,h,e⟩ := a
  obtain ⟨_,k,r⟩ := b
  refine ⟨_,down h k,fun x => ?_⟩
  rw [Countdown.value,e,r]

theorem complement (w : Word) : value (w.map Bool.not) + value w + 1 = 2^w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.map_cons,value,value,List.length_cons,Nat.pow_succ]
    cases b <;> simp only [Bool.not_true,Bool.not_false,Bool.toNat_true,Bool.toNat_false] <;> omega

def pad (u v : Word) : Word := u ++ (false :: List.replicate v.length false)

theorem pad_value (u v : Word) : value (pad u v) = value u := by
  induction u with
  | nil =>
    change value (false :: List.replicate v.length false) = 0
    rw [← field_zero,value,Controller.value_field _ _ (Nat.two_pow_pos _)]
    rfl
  | cons b u ih =>
    change value (b :: pad u v) = _
    rw [value,value,ih]

theorem pad_space {u v : X → Word} (a : Space s u) (b : Space s v) :
    Space s (fun x => pad (u x) (v x)) := by
  apply ((a.pair b).map (cat_poly firstWord_polyTime
    (cat_poly (const_poly [false]) (repeat_poly false secondWord_polyTime)))).change
  intro x
  rw [firstWord_pair,secondWord_pair]
  rfl

theorem pad_sum (u v : Word) : value u + value v < 2^(pad u v).length := by
  have hu : value u < 2^(u.length + v.length) :=
    (counter_bound u).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hv : value v < 2^(u.length + v.length) :=
    (counter_bound v).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [pad,List.length_append,List.length_cons,List.length_replicate,← Nat.add_assoc,Nat.pow_succ]
  omega

theorem add (a : Short s f) (b : Short s g) : Short s (fun x => f x + g x) := by
  obtain ⟨u,h,e⟩ := a
  obtain ⟨v,k,r⟩ := b
  have p := pad_space h k
  have c := map_poly Bool.not polyTime_id
  refine ⟨_,(down (p.map c) k).map c,fun x => ?_⟩
  let w := pad (u x) (v x)
  have j := complement (decrement^[value (v x)] (w.map Bool.not))
  rw [Countdown.value,Countdown.width,List.length_map] at j
  have m := complement w
  have l : value (u x) + value (v x) < 2^w.length := pad_sum _ _
  have i : value w = value (u x) := pad_value _ _
  dsimp only
  rw [← e,← r]
  change value ((decrement^[value (v x)] (w.map Bool.not)).map Bool.not) = _
  omega

theorem succ (a : Short s f) : Short s (fun x => f x + 1) := a.add (const s 1)

#print axioms half
#print axioms mod
#print axioms sub
#print axioms add
#print axioms succ
end Short
end Bridge.Workspace
