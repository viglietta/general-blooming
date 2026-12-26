import ClearWire
import ConvexUnfolding.Machines.SignedRationalField

namespace PairedInteger
open Complexity ConvexUnfolding Bridge.GateInit FiniteDrawing.Compile.Serial
open TargetRuntime.BinaryArithmetic
open SectionE.SignedRationalNormalization
open SectionF.SignedRationalField

namespace Rational

def pack (w : Word) : Word :=
  pairWords (sign w) (pairWords (canonical (numerator w)) (canonical (denominator w)))

theorem pack_poly : PolyTime pack :=
  pair_poly sign_polyTime (pair_poly (canonical_poly.comp numerator_polyTime)
    (canonical_poly.comp denominator_polyTime))

theorem pack_exact (s : Bool) (n d : Word) (h : 0 < value d)
    (g : (value n).gcd (value d) = 1) (z : value n = 0 → s = false) :
    pack (encode s n d) = qcode (signedValue s n d) := by
  have a : (signedInt s (value n)).natAbs = value n := by
    cases s <;> simp [signedInt]
  have b : decide (signedInt s (value n) < 0) = s := by
    cases s
    · simp [signedInt]
    · have p : 0 < value n := Nat.pos_of_ne_zero (by intro h; cases z h)
      simp [signedInt,p]
  have cop : (signedInt s (value n)).natAbs.Coprime (value d) := by
    rw [a]; exact g
  rw [signedValue_eq,← Rat.mk_eq_mkRat _ _ (Nat.ne_of_gt h) cop]
  simp only [pack,sign_encode,numerator_encode,denominator_encode,canonical_eq,qcode,a,b]

def finish (w : Word) : Word :=
  if decide (trim (denominator w) = []) then qcode 0 else pack (normalizeWord w)

theorem finish_poly : PolyTime finish :=
  Bridge.SourceSpace.branch (eq_poly (trim_polyTime.comp denominator_polyTime) (const_poly []))
    (const_poly _) (pack_poly.comp normalizeWord_polyTime)

theorem finish_exact (s : Bool) (n d : Word) :
    finish (encode s n d) = qcode (signedValue s n d) := by
  simp only [finish,denominator_encode,decide_eq_true_eq,trim_eq_nil_iff]
  split
  · rename_i h
    rw [signedValue_eq,h,Rat.mkRat_zero]
  · rename_i h
    obtain ⟨_,_,a,b,c⟩ := normalized_fields s n d (Nat.pos_of_ne_zero h)
    rw [normalizeWord_encoded,pack_exact _ _ _ a b c,normalized_value _ _ _ (Nat.pos_of_ne_zero h)]

theorem parts (q : ℚ) :
    qcode q = encode (decide (q.num < 0)) (digits q.num.natAbs) (digits q.den) := rfl

theorem recover (q : ℚ) :
    signedValue (decide (q.num < 0)) (digits q.num.natAbs) (digits q.den) = q := by
  rw [signedValue_eq,digits_value,digits_value]
  have h : signedInt (decide (q.num < 0)) q.num.natAbs = q.num := by
    by_cases a : q.num < 0
    · simp [signedInt,a,abs_of_neg a]
    · simp [signedInt,a,abs_of_nonneg (le_of_not_gt a)]
  rw [h,Rat.mkRat_self]

theorem pos (q : ℚ) : 0 < value (digits q.den) :=
  (digits_value q.den).symm ▸ q.den_pos

theorem mul (a b : ℚ) :
    finish (ratMul (pairWords (qcode a) (qcode b))) = qcode (a * b) := by
  rw [parts a,parts b,ratMul_encode,finish_exact,ratMul_value,recover,recover]

theorem add (a b : ℚ) :
    finish (ratAdd (pairWords (qcode a) (qcode b))) = qcode (a + b) := by
  rw [parts a,parts b,ratAdd_encode,finish_exact,ratAdd_value _ _ _ _ _ _ (pos a) (pos b),recover,recover]

theorem sub (a b : ℚ) :
    finish (ratSub (pairWords (qcode a) (qcode b))) = qcode (a - b) := by
  rw [parts a,parts b,ratSub_encode,finish_exact,ratSub_value _ _ _ _ _ _ (pos a) (pos b),recover,recover]

theorem div (a b : ℚ) :
    finish (ratDiv (pairWords (qcode a) (qcode b))) = qcode (a / b) := by
  rw [parts a,parts b,ratDiv_encode,finish_exact,ratDiv_value,recover,recover]

theorem neg (a : ℚ) : finish (ratNeg (qcode a)) = qcode (-a) := by
  rw [parts a,ratNeg_encode,finish_exact,ratNeg_value,recover]

theorem inv (a : ℚ) : finish (ratInv (qcode a)) = qcode a⁻¹ := by
  rw [parts a,ratInv_encode,finish_exact,ratInv_value,recover]

theorem less (a b : ℚ) :
    SectionE.SignedRationalComparison.comparisonWord (pairWords (qcode a) (qcode b)) =
      [decide (a < b)] := by
  rw [parts a,parts b,SectionE.SignedRationalComparison.comparisonWord_rat _ _ _ _ _ _ (pos a) (pos b),
    recover,recover]

end Rational

#print axioms Rational.finish_exact
#print axioms Rational.div
end PairedInteger
