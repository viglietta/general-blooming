import SolverStream
import SolverDigitCompare

namespace Bridge.Workspace
open Complexity

def Wide {X : Type} (s : X → Word) (f : X → ℕ) :=
  Readable s f ∧ ∃ n : X → ℕ, Short s n ∧ ∀ x, f x < 2^(n x)

variable {X Y : Type} {s : X → Word} {t : Y → Word} {a b : X → ℕ}

theorem Short.wide (h : Short s a) : Wide s a :=
  ⟨h.readable, a, h, fun _ => Nat.lt_two_pow_self⟩

namespace Wide

theorem read (h : Wide s a) : Readable s a := h.1

theorem const (s : X → Word) (n : ℕ) : Wide s (fun _ => n) := (Short.const s n).wide

theorem change (ha : Wide s a) (h : ∀ x, a x = b x) : Wide s b := (funext h) ▸ ha

theorem lift (ha : Wide s a) (x : Y → X) (hu : Space t (fun y => s (x y))) :
    Wide t (fun y => a (x y)) := by
  obtain ⟨n,hn,bd⟩ := ha.2
  exact ⟨Readable.lift ha.read x hu, _, hn.lift x hu, fun y => bd (x y)⟩

theorem pull (ha : Wide s a) (x : Y → X) : Wide (fun y => s (x y)) (fun y => a (x y)) :=
  ha.lift x (Space.id _)

theorem joint (ha : Wide s a) (hb : Wide s b) :
    ∃ n : X → ℕ, Short s n ∧ (∀ x, a x < 2^(n x)) ∧ ∀ x, b x < 2^(n x) := by
  obtain ⟨m,hm,la⟩ := ha.2
  obtain ⟨n,hn,lb⟩ := hb.2
  exact ⟨_,hm.add hn,
    fun x => (la x).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)),
    fun x => (lb x).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))⟩

theorem add (ha : Wide s a) (hb : Wide s b) : Wide s (fun x => a x + b x) := by
  obtain ⟨n,hn,la,lb⟩ := ha.joint hb
  refine ⟨Readable.add ha.read hb.read,_,hn.succ,fun x => ?_⟩
  dsimp only
  rw [Nat.pow_succ]
  have := la x
  have := lb x
  omega

theorem mul (ha : Wide s a) (hb : Wide s b) : Wide s (fun x => a x * b x) := by
  obtain ⟨m,hm,la⟩ := ha.2
  obtain ⟨n,hn,lb⟩ := hb.2
  refine ⟨Readable.mul ha.read hb.read,_,hm.add hn,fun x => ?_⟩
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (la x) (lb x)

theorem lt_bit (ha : Wide s a) (hb : Wide s b) :
    Space s (fun x => [decide (a x < b x)]) := by
  obtain ⟨_,hn,la,lb⟩ := ha.joint hb
  exact Readable.lt_bit ha.read hb.read hn la lb

theorem eq_bit (ha : Wide s a) (hb : Wide s b) :
    Space s (fun x => [decide (a x = b x)]) := by
  obtain ⟨_,hn,la,lb⟩ := ha.joint hb
  exact Readable.eq_bit ha.read hb.read hn la lb

#print axioms Short.wide
#print axioms lift
#print axioms add
#print axioms mul
#print axioms lt_bit
#print axioms eq_bit
end Wide
end Bridge.Workspace
