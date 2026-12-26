import SolverCounter
import SolverOrbit

namespace Bridge.Workspace
open Complexity ConvexUnfolding SectionE.RegisteredPairMaps

namespace Countdown
variable {X : Type} (s : X → Word) (step : X → X)

def code (z : X × Word) := pairWords (s z.1) z.2
def advance (z : X × Word) := (step z.1,decrement z.2)
def halt (z : X × Word) := emptyCounter z.2

theorem first : Space (code s) (fun z => s z.1) :=
  (Space.poly firstWord_polyTime).change fun _ => firstWord_pair _ _
theorem second : Space (code s) (fun z => z.2) :=
  (Space.poly secondWord_polyTime).change fun _ => secondWord_pair _ _

theorem advance_space (h : Space s (fun x => s (step x))) :
    Space (code s) (fun z => code s (advance step z)) :=
  (h.lift Prod.fst (first s)).pair ((second s).map decrement_poly)

theorem run (x : X) (w : Word) (k : ℕ) :
    (advance step)^[k] (x,w) = (step^[k] x,decrement^[k] w) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih]; simp only [advance,Function.iterate_succ_apply']

theorem width (w : Word) (k : ℕ) : (decrement^[k] w).length = w.length := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',decrement_length,ih]

theorem value (w : Word) (k : ℕ) :
    Controller.value (decrement^[k] w) = Controller.value w - k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',decrement_value,ih,Nat.sub_sub]

theorem halt_iff (x : X) (w : Word) (k : ℕ) :
    halt ((advance step)^[k] (x,w)) = true ↔ Controller.value w ≤ k := by
  rw [run,halt,emptyCounter_ok,value,Nat.sub_eq_zero_iff_le]

end Countdown

open Countdown
theorem Space.iterate {X Y : Type} {s : X → Word} {u : Y → Word}
    (start : Y → X) (step : X → X) (count : Y → Word)
    (a : Space u (fun y => s (start y))) (b : Space s (fun x => s (step x)))
    (c : Space u count) {size : ℕ → ℕ} (p : PolynomialBound size)
    (live : ∀ y k, k ≤ Controller.value (count y) →
      (s (step^[k] (start y))).length ≤ size (u y).length) :
    Space u (fun y => s (step^[Controller.value (count y)] (start y))) := by
  obtain ⟨d,l,h⟩ := c.length
  have lim := (((PolynomialBound.constant 2).mul p).add (PolynomialBound.constant 1)).add
    (PolynomialBound.power d l)
  have z := Space.orbit (s:=Countdown.code s) (fun y => (start y,count y)) (advance step) halt
    (a.pair c) (advance_space s step b) ((second s).map emptyCounter_poly)
    (fun y => Controller.value (count y)) lim
    (fun y k hk => by
      rw [Countdown.run,Countdown.code,pairWords_length,width]
      exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (live y k hk)) 1) (h y))
    (fun y k hk => by
      rw [← Bool.not_eq_true,halt_iff]
      exact Nat.not_le.mpr hk)
    (fun y => (halt_iff _ _ _ _).mpr le_rfl)
  apply (z.map firstWord_polyTime).change
  intro y
  rw [Countdown.run,Countdown.code,firstWord_pair]

#print axioms Space.iterate
end Bridge.Workspace
