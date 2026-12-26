import SourceTableControl

namespace FreeNet.Source.Table
open Complexity ConvexUnfolding Bridge Bridge.GateInit Bridge.SourceSpace
open SectionE.RegisteredPairMaps
open Bridge.Emit (after)
open TargetRuntime.BinaryArithmetic

def bound (n : Nat) := 2*n + 2*(room n + 1) + 3 + budget (room n)

theorem bound_poly : PolynomialBound bound := by
  have two := PolynomialBound.constant 2
  exact (((two.mul PolynomialBound.identity).add
    (two.mul (room_poly.add (PolynomialBound.constant 1)))).add
      (PolynomialBound.constant 3)).add (budget_poly.comp room_poly)

theorem monotone {m n : Nat} (h : m ≤ n) : budget m ≤ budget n := by
  unfold budget
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) (by omega))

def slot (w : Word) (i : Nat) := Controller.field (room w.length+1) i
def candidate (w : Word) (i : Nat) := after (Controller.field (room w.length) i)

theorem slot_length (w : Word) (i : Nat) : (slot w i).length = room w.length+1 :=
  Controller.length_field _ _

theorem candidate_size (w : Word) (i : Nat) : (candidate w i).length ≤ room w.length := by
  exact (Emit.after_bound _).trans (Controller.length_field _ _).le

theorem pickup_next (w : Word) (i : Nat) (hi : i+1 ≤ 2^(room w.length)) :
    pickup (slot w (i+1)) = candidate w i := by
  rw [pickup,List.length_tail,slot_length,slot,field_pred _ hi,Nat.add_sub_cancel,field_mid]
  rfl

theorem small (w : Word) (i : Nat) {s : Word} (hs : s.length ≤ budget (room w.length)) :
    (state w (slot w i) s).length ≤ bound w.length := by
  simp only [state,List.length_cons,pairWords_length,slot_length,bound]
  omega

theorem ready (w : Word) (i : Nat) :
    (state w (slot w i) []).length ≤ bound w.length := small _ _ (Nat.zero_le _)

theorem nested (w : Word) (i : Nat) {s : Word} {b r : Bool}
    (h : Cycle.Trace cycle (budget (room w.length)) s b)
    (rest : Cycle.Trace step (bound w.length) (state w (slot w i) []) r) :
    Cycle.Trace step (bound w.length) (state w (slot w i) s) (b || r) := by
  induction h with
  | @finish x b fit out =>
    cases b
    · exact .next (small w i fit) (by rw [←state,running,resume,out]; rfl) rest
    · exact .finish (small w i fit) (by rw [←state,running,resume,out]; rfl)
  | @next x y b fit out _ ih =>
    exact .next (small w i fit) (by rw [←state,running,resume,out]; rfl) ih

theorem enlarge {j k : Nat} {s : Word} {b : Bool}
    (h : Cycle.Trace cycle j s b) (le : j ≤ k) : Cycle.Trace cycle k s b := by
  induction h with
  | finish a c => exact .finish (a.trans le) c
  | next a c _ ih => exact .next (a.trans le) c ih

def result (w : Word) : Nat → Bool
  | 0 => false
  | i+1 => (qualifies w (candidate w i) && graph (candidate w i)) || result w i

theorem scan (w : Word) (i : Nat) (hi : i ≤ 2^(room w.length)) :
    Cycle.Trace step (bound w.length) (state w (slot w i) []) (result w i) := by
  induction i with
  | zero =>
    have z : zero (slot w 0) = true := by simp [zero,slot,field_zero]
    exact .finish (ready w _) (by rw [←state,idle,enter,z]; rfl)
  | succ i ih =>
    have rest := ih (by omega)
    have nz := field_nonzero i hi
    have dec := field_pred i hi
    have nxt := pickup_next w i hi
    have nz' : zero (slot w (i+1)) = false := nz
    have dec' : pred (slot w (i+1)) = slot w i := dec
    cases hy : qualifies w (candidate w i)
    · rw [result,hy,Bool.false_and,Bool.false_or]
      exact .next (ready w _) (by rw [←state,idle,enter,nz',nxt,dec',hy]; rfl) rest
    · rw [result,hy,Bool.true_and]
      have run := nested w i (enlarge (trace (candidate w i)) (monotone (candidate_size w i))) rest
      exact .next (ready w _) (by rw [←state,idle,enter,nz',nxt,dec',hy]; rfl) run

def acceptsTable (w : Word) := result w (2^(room w.length))

theorem history (w : Word) :
    Cycle.Trace step (bound w.length) (setup w) (acceptsTable w) := by
  have st : SourceSpace.top (pad w) = slot w (2^(room w.length)) := by
    rw [SourceSpace.top,pad_length,slot,field_top]
  rw [setup,st]
  exact scan w _ (le_refl _)

end FreeNet.Source.Table
