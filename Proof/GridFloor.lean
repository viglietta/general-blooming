import RatComputeGeometry
import BoundedFold
import CompileCounts

namespace PairedInteger
open Complexity ConvexUnfolding Bridge.GateInit
open TargetRuntime.BinaryArithmetic
open FiniteDrawing.Compile.Serial (Computes)
open Bridge.Emit (ones ones_length)
open SectionI.Reg3 (powTwoW_polyTime powTwoW_eq value_pw)

def truncInt (x : ℚ) : ℤ :=
  if x.num < 0 then -((x.num.natAbs/x.den : ℕ):ℤ) else ((x.num.natAbs/x.den : ℕ):ℤ)

def whole (x : ℚ) : ℚ :=
  if x < (truncInt x:ℚ) then (truncInt x:ℚ) - 1 else (truncInt x:ℚ)

theorem trunc_bounds (x : ℚ) :
    (truncInt x:ℝ) - 1 < (x:ℝ) ∧ (x:ℝ) < (truncInt x:ℝ)+1 := by
  have h : 0 < (x.den:ℝ) := by exact_mod_cast x.den_pos
  have eq : |(x.num:ℝ)| = (x.num.natAbs:ℝ) := by simp
  have lo : ((x.num.natAbs / x.den : ℕ):ℝ) * x.den ≤ |(x.num:ℝ)| := by
    have e := Nat.div_mul_le_self x.num.natAbs x.den
    rw [eq]
    exact_mod_cast e
  have hi : |(x.num:ℝ)| < (((x.num.natAbs / x.den : ℕ):ℝ) + 1) * x.den := by
    have e := (Nat.div_lt_iff_lt_mul x.den_pos).mp (Nat.lt_succ_self (x.num.natAbs/x.den))
    rw [eq]
    exact_mod_cast e
  rw [Rat.cast_def,lt_div_iff₀ h,div_lt_iff₀ h]
  unfold truncInt
  split
  · rename_i g
    have a : (x.num:ℝ) < 0 := by exact_mod_cast g
    rw [abs_of_neg a] at lo hi
    simp only [Int.cast_neg,Int.cast_natCast]
    constructor <;> linarith
  · rename_i g
    have a : 0 ≤ (x.num:ℝ) := by exact_mod_cast le_of_not_gt g
    rw [abs_of_nonneg a] at lo hi
    simp only [Int.cast_natCast]
    constructor <;> linarith

theorem whole_floor (x : ℚ) : whole x = (⌊(x:ℝ)⌋:ℚ) := by
  obtain ⟨a,b⟩ := trunc_bounds x
  unfold whole
  split
  · rename_i h
    have e : (x:ℝ) < (truncInt x:ℝ) := by exact_mod_cast h
    have p : ⌊(x:ℝ)⌋ = truncInt x - 1 := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> linarith
    rw [p]
    push_cast
    rfl
  · rename_i h
    have e : (truncInt x:ℝ) ≤ (x:ℝ) := by exact_mod_cast le_of_not_gt h
    rw [Int.floor_eq_iff.mpr (And.intro e b)]

variable {X : Type} {s : X → Word} {a : X → ℚ} {n : X → ℕ}

theorem Q.truncated (f : Q s a) : Q s (fun x => (truncInt (a x):ℚ)) := by
  unfold Q qcode at f
  have d := Q.nat (quotient_bits f.snd.fst f.snd.snd)
  apply (f.fst.choose d.neg d).change
  intro x
  simp only [List.headD_cons,decide_eq_true_eq,truncInt,apply_ite Int.cast,apply_ite qcode]
  simp only [Int.cast_neg,Int.cast_natCast]

theorem Q.whole (f : Q s a) : Q s (fun x => PairedInteger.whole (a x)) :=
  Q.ite (f.lt f.truncated) (f.truncated.sub (Q.const s 1)) f.truncated

theorem Tally.digits (h : Tally s n) : Computes s (fun x => PairedInteger.digits (n x)) := by
  apply ((h.map (len_poly polyTime_id polyTime_id)).map canonical_poly).change
  intro x
  simp only [canonical_eq,ones_length,← Bridge.GateInit.conv,
    Bridge.Controller.value_field _ _ Nat.lt_two_pow_self]

theorem Tally.asRat (h : Tally s n) : Q s (fun x => (n x:ℚ)) :=
  Q.nat h.digits

theorem Tally.binaryPower (h : Tally s n) : Q s (fun x => (2:ℚ)^(n x)) := by
  have d : Computes s (fun x => PairedInteger.digits (2^(n x))) := by
    apply ((h.map powTwoW_polyTime).map canonical_poly).change
    intro x
    rw [canonical_eq,powTwoW_eq,value_pw,ones_length]
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using Q.nat d

theorem Tally.bits (h : Tally s n) : Tally s (fun x => (n x).log2.succ) := by
  apply (Tally.length h.digits).change
  intro x
  simp [PairedInteger.digits,Bridge.Controller.length_field]

#print axioms Q.whole
#print axioms whole_floor
#print axioms Tally.binaryPower
#print axioms Tally.bits
end PairedInteger
