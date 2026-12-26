import CompileLength
import CompileWord
import Complexity.PolynomialBound

namespace FiniteDrawing.Compile.EncodedSize
open LeanCanny LeanCanny.Connectivity LeanCanny.ETR.Codec
open FreeNet.Physical.Drawing (decodeFile decode_iff round_trip)
open SaddleShell Complexity

def cost (m b k t : ℕ) := 2*m + 12 + (14 + (4*b + 2*m + 16)*k)*t

theorem polynomial {b k t : ℕ → ℕ}
    (hb : PolynomialBound b) (hk : PolynomialBound k) (ht : PolynomialBound t) :
    PolynomialBound (fun m => cost m (b m) (k m) (t m)) := by
  have twice := (PolynomialBound.constant 2).mul PolynomialBound.identity
  have node := (((PolynomialBound.constant 4).mul hb).add twice).add
    (PolynomialBound.constant 16)
  exact (twice.add (PolynomialBound.constant 12)).add
    (((PolynomialBound.constant 14).add (node.mul hk)).mul ht)

variable (r : ContactPolicy) (s : Bool)

def blocks (x : Binary.File) (b k t : ℕ) :=
  bounded b k ((file x).space r s) ∧ bounded b k ((file x).ends false) ∧
  bounded b k ((file x).ends true) ∧
  ((file x).space r s).size + ((file x).ends false).size + ((file x).ends true).size ≤ t

theorem valid {x : Binary.File} {b k t : ℕ} (h : blocks r s x b k t) :
    (compile r s (Binary.code x)).length ≤ cost (Binary.code x).length b k t := by
  unfold compile
  rw [round_trip]
  obtain ⟨hs,ha,hb,ht⟩ := h
  apply (emitWord_bound (number x) hs ha hb).trans
  have d := dimension_bound x
  apply Nat.add_le_add
  · omega
  · exact Nat.mul_le_mul (Nat.add_le_add_left
      (Nat.mul_le_mul_right k (by omega)) 14) ht

theorem rejected {w : Word} (h : decodeFile w = none) :
    (compile r s w).length = 12 := by
  unfold compile
  rw [h]
  change (Input.whole ⟨0,.falsum⟩).encode.length = 12
  have nil : (Data.l []).size = 2 := Data.size_empty
  simp only [Input.encode, Input.toData, Data.length_toBits, ETR.Formula.toData, unary,
    List.replicate_succ, List.replicate_zero, Data.cons_size, nil]

theorem all_words {b k t : ℕ → ℕ}
    (bounds : ∀ x : Binary.File, let m := (Binary.code x).length
      blocks r s x (b m) (k m) (t m))
    (w : Word) :
    (compile r s w).length ≤ cost w.length (b w.length) (k w.length) (t w.length) := by
  cases h : decodeFile w with
  | none =>
    rw [rejected r s h]
    unfold cost
    omega
  | some x =>
    rw [← (decode_iff w x).mp h]
    exact valid r s (bounds x)

theorem polynomial_output {b k t : ℕ → ℕ}
    (hb : PolynomialBound b) (hk : PolynomialBound k) (ht : PolynomialBound t)
    (bounds : ∀ x : Binary.File, let m := (Binary.code x).length
      blocks r s x (b m) (k m) (t m)) :
    ∃ p, PolynomialBound p ∧ ∀ w : Word, (compile r s w).length ≤ p w.length :=
  ⟨_, polynomial hb hk ht, all_words r s bounds⟩

#print axioms polynomial_output
end FiniteDrawing.Compile.EncodedSize
