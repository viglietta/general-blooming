import CompileContext
import ExplicitFile
import ConvexUnfolding.Machines.Arithmetic.RegisteredBinaryQuotient
import ConvexUnfolding.Machines.Arithmetic.RegisteredBinaryMultiply

namespace PairedInteger
open Complexity ConvexUnfolding Bridge.GateInit
open TargetRuntime.BinaryArithmetic
open SectionF.RegisteredListFold
open FiniteDrawing.Compile.Serial (Computes)
open Bridge.Controller (field)

def digits (n : ℕ) : Word := field (n.log2+1) n

theorem digits_value (n : ℕ) : value (digits n) = n := by
  rw [digits, ← Bridge.GateInit.conv, Bridge.Controller.value_field _ _ Nat.lt_log2_self]

def canonical (w : Word) : Word := if trim w = [] then [false] else trim w

theorem canonical_poly : PolyTime canonical := by
  refine polyTime_congr (fun w => ?_) (cond_poly (eq_poly trim_polyTime (const_poly []))
    (const_poly [false]) trim_polyTime)
  simp [canonical]

theorem canonical_eq (w : Word) : canonical w = digits (value w) := by
  unfold canonical
  split
  · rename_i h
    rw [← trim_value w, h]
    rfl
  · rename_i h
    have k := canonical_lower _ (trim_canonical w) h
    rw [← trim_value w]
    have e : (trim w).length = (value (trim w)).log2 + 1 := by
      have p := value_lt_pow_length (trim w)
      have nv : value (trim w) ≠ 0 := ne_of_gt ((Nat.two_pow_pos _).trans_le k)
      have q := (Nat.log2_lt nv).mpr p
      have l := (Nat.le_log2 nv).mpr k
      omega
    rw [digits, ← e, field_value]

variable {X : Type} {s : X → Word} {a b : X → ℕ}

def Times (w : Word) := trim (multiplyWord w)

theorem Times_time : PolyTime Times := trim_polyTime.comp multiplyWord_polyTime

theorem Times_val (u v : Word) : value (Times (pairWords u v)) = value u * value v := by
  rw [Times,trim_value,multiplyWord_pair_value]

theorem Times_size (u v : Word) : (Times (pairWords u v)).length ≤ u.length + 1*v.length + 0 := by
  apply trim_length_of_value_lt
  rw [multiplyWord_pair_value, one_mul, Nat.add_zero, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (value_lt_pow_length u) (value_lt_pow_length v)
