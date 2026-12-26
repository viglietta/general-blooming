import SolverContactRadiusInteger
import SolverContactRadiusTest
import SolverShortSize

namespace FiniteDrawing.FiniteZero.ContactRadius
open Complexity Bridge.Workspace
noncomputable section

def firstBits (h : ℕ) := h+2
def evalBits (D h r : ℕ) := D + (h + r*D)
def precisionBits (D h : ℕ) := evalBits D h (firstBits h) + 2
def lastBits (N D h : ℕ) :=
  evalBits N (evalBits D h (firstBits h)) (precisionBits D h) + 2

theorem room (h : ℕ) : 2^h + 1 < 2^(h+2) := by
  rw [pow_add]
  have one : 1 ≤ 2^h := Nat.one_le_two_pow
  omega

theorem height_after {H h : ℕ} (small : H ≤ 2^h) (D r : ℕ) :
    grow D H (2^r) ≤ 2^(evalBits D h r) := by
  rw [grow,evalBits,pow_add,pow_add,pow_mul]
  exact Nat.mul_le_mul (show D+1 ≤ 2^D from Nat.lt_two_pow_self)
    (Nat.mul_le_mul small le_rfl)

theorem dyadic {q : Table} {n N D h : ℕ}
    (nz : Active n N D q) (height : Height n N D (2^h) q) :
    ∃ i j, Cuts n N D i j (realTable q)
      (2^(firstBits h)) (2^(lastBits N D h)) ((2^(precisionBits D h) : ℝ)⁻¹) := by
  have a := height_after (H:=2^h) (h:=h) le_rfl D (firstBits h)
  have b := height_after a N (precisionBits D h)
  have cut := integer_cuts (R:=2^(firstBits h)) (L:=2^(precisionBits D h))
    (S:=2^(lastBits N D h)) nz height (room h)
    (lt_of_le_of_lt (Nat.succ_le_succ a) (room _))
    (lt_of_le_of_lt (Nat.succ_le_succ b) (room _))
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using cut

theorem dyadic_space {X : Type} {s : X → Word} {N D h : X → ℕ}
    (hn : Short s N) (hd : Short s D) (hh : Short s h) :
    Short s (fun x => firstBits (h x)) ∧
    Short s (fun x => precisionBits (D x) (h x)) ∧
    Short s (fun x => lastBits (N x) (D x) (h x)) := by
  have r := hh.add (Short.const s 2)
  have a := hd.add (hh.add (r.mul hd))
  have l := a.add (Short.const s 2)
  exact ⟨r,l,(hn.add (a.add (l.mul hn))).add (Short.const s 2)⟩

theorem dyadic_certificate {X Y Z : Type} [MetricSpace Z]
    {A : Set X} {B : Set Y} {f : X → ℝ} {k : Y → ℝ}
    {a : X → Z} {b : Y → Z} {q : Table} {n N D h : ℕ}
    (nz : Active n N D q) (height : Height n N D (2^h) q)
    (law : ∀ t ≥ (2^(firstBits h) : ℝ), ∀ u ≥ (2^(lastBits N D h) : ℝ),
      equation n N D (realTable q) t u (bounded A B f k a b t u) = 0) :
    Certificate A B f k a b (2^(firstBits h)) (2^(lastBits N D h))
      ((2^(precisionBits D h) : ℝ)⁻¹) := by
  obtain ⟨i,j,cuts⟩ := dyadic nz height
  exact ⟨n,N,D,i,j,realTable q,cuts,law⟩

#print axioms dyadic_space
#print axioms dyadic_certificate
end
end FiniteDrawing.FiniteZero.ContactRadius
