import SolverShort
import SolverQuantify

namespace Bridge.Workspace.Short
open Complexity ConvexUnfolding GateInit SectionE.RegisteredPairMaps
open Emit (ones)

variable {X : Type} {s : X → Word} {a b : X → ℕ}

theorem zero_bit (ha : Short s a) : Space s (fun x => [decide (a x = 0)]) := by
  obtain ⟨w,hw,e⟩ := ha
  apply (hw.map emptyCounter_poly).change
  intro x
  rw [emptyCounter_eq,e]

theorem le_bit (ha : Short s a) (hb : Short s b) :
    Space s (fun x => [decide (a x ≤ b x)]) := by
  apply (ha.sub hb).zero_bit.change
  intro x
  simp [Nat.sub_eq_zero_iff_le]

theorem lt_bit (ha : Short s a) (hb : Short s b) :
    Space s (fun x => [decide (a x < b x)]) := by
  apply (ha.succ.le_bit hb).change
  intro x
  simp

theorem eq_bit (ha : Short s a) (hb : Short s b) :
    Space s (fun x => [decide (a x = b x)]) := by
  apply ((ha.sub hb).add (hb.sub ha)).zero_bit.change
  intro x
  simp only [List.cons.injEq,and_true]
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  omega

theorem of_bit {p : X → Bool} (h : Space s (fun x => [p x])) :
    Short s (fun x => (p x).toNat) := by
  exact ⟨_,h,fun x => by simp [Controller.value]⟩

theorem as_bit {f : X → ℕ} (h : Short s f) :
    Space s (fun x => [decide (f x = 1)]) :=
  h.eq_bit (const s 1)

theorem down_mul {w u v : X → Word} (hw : Space s w) (hu : Space s u) (hv : Space s v) :
    Space s (fun x => decrement^[Controller.value (u x)*Controller.value (v x)] (w x)) := by
  let code (z : Word × Word) := pairWords z.1 z.2
  let start (x : X) := (u x,w x)
  let step (z : Word × Word) := (z.1,decrement^[Controller.value z.1] z.2)
  have first : Space code (fun z => z.1) :=
    (Space.poly firstWord_polyTime).change fun _ => firstWord_pair _ _
  have second : Space code (fun z => z.2) :=
    (Space.poly secondWord_polyTime).change fun _ => secondWord_pair _ _
  have advance : Space code (fun z => code (step z)) := first.pair (down second first)
  have run (x : X) (k : ℕ) :
      step^[k] (start x) = (u x,decrement^[Controller.value (u x)*k] (w x)) := by
    induction k with
    | zero => simp [start]
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih,Nat.mul_succ,Nat.add_comm,Function.iterate_add_apply]
  obtain ⟨c,k,h⟩ := (hu.pair hw).length
  have result := Space.iterate (s:=code) start step v (hu.pair hw) advance hv
    (PolynomialBound.power c k) (fun x j _ => by
      simp only [run,code,pairWords_length,Countdown.width]
      simpa only [pairWords_length] using h x)
  apply (result.map secondWord_polyTime).change
  intro x
  simp only [run,code,secondWord_pair]

theorem mul (ha : Short s a) (hb : Short s b) : Short s (fun x => a x * b x) := by
  obtain ⟨u,hu,ea⟩ := ha
  obtain ⟨v,hv,eb⟩ := hb
  let full (x : X) := ones ((u x).length + (v x).length)
  have cap : Space s full := by
    apply ((hu.cat hv).map (repeat_poly true polyTime_id)).change
    intro x
    rw [List.length_append]
    rfl
  have remainder := down_mul cap hu hv
  apply ((ofWord cap).sub (ofWord remainder)).change
  intro x
  have fits : Controller.value (u x)*Controller.value (v x) ≤ Controller.value (full x) := by
    apply Nat.le_of_lt_succ
    unfold full
    rw [Nat.succ_eq_add_one,Search.maximum,pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (counter_bound _) (counter_bound _)
  rw [Countdown.value,Nat.sub_sub_self fits,ea,eb]

#print axioms lt_bit
#print axioms eq_bit
#print axioms of_bit
#print axioms as_bit
#print axioms mul
end Bridge.Workspace.Short
