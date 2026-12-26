import SolverShellShiftGuard

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Count
open Complexity ConvexUnfolding Bridge.Emit
open SectionI.Reg (rangeW_polyTime)
open FiniteDrawing.Compile.Serial (Computes)
open FiniteDrawing.Compile.Indexed (ones_add)
set_option maxHeartbeats 250000

private theorem prefix_tally (n a : ℕ) :
    (List.range n).flatMap (fun j => if j < a then [true] else []) = ones (min n a) := by
  induction n with
  | zero => simp [ones]
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,ih]
    by_cases h : n < a
    · rw [min_eq_left h.le,min_eq_left (show n+1 ≤ a from h)]
      simp only [List.flatMap_cons,List.flatMap_nil,ite_eq_left h,List.append_nil]
      exact ones_add n 1
    · rw [min_eq_right (not_lt.mp h),min_eq_right ((not_lt.mp h).trans (Nat.le_succ _))]
      simp [h]

variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ}

theorem quotient (d : ℕ) (hd : 0 < d) (h : Count s n) : Count s (fun x => n x / d) := by
  have a := Count.mul (Count.const (Scalar.indexed s) d)
    (Count.add (Count.index s) (Count.const _ 1))
  have b : Count (Scalar.indexed s) (fun y => n y.1) :=
    h.weaken (A:=fun _ => ℕ) (fun _ => ones)
  have t := isZero (P:=fun y : Σ _ : Ω, ℕ => y.2 < n y.1 / d)
    (Count.sub a b) (fun y => by
                           change y.2 < n y.1 / d ↔ d * (y.2 + 1) - n y.1 = 0
                           rw [Nat.sub_eq_zero_iff_le,mul_comm d]
                           exact Nat.le_div_iff_mul_le hd)
  have c : Computes (Scalar.indexed s)
      (fun y => if y.2 < n y.1 / d then [true] else []) := by
    apply (t.choose (Computes.const _ [true]) (Computes.const _ [])).change
    intro y
    simp [List.headD]
  have w := Computes.many (A:=fun _ => ℕ) (c:=fun _ => ones)
    (l:=fun x => List.range (n x)) (fun x j => if j < n x / d then [true] else [])
    ((h.map rangeW_polyTime).change fun x => range_spec (n x)) c
  exact w.change fun x => by rw [prefix_tally,min_eq_right (Nat.div_le_self _ _)]

theorem half (h : Count s n) : Count s (fun x => n x / 2) := quotient 2 (by decide) h

theorem parity (h : Count s n) : Count s (fun x => n x % 2) :=
  (Count.sub h (Count.mul (Count.const s 2) (half h))).change fun x => by
    exact congrArg Bridge.Emit.ones (show n x - 2 * (n x / 2) = n x % 2 by omega)

#print axioms half
#print axioms parity
end FreeNet.Distributed.Twelve.ShellScale.Code.Count
