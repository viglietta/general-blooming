import SolverSize
import SolverDegreeBound

namespace FiniteDrawing.Signs
open LeanCanny.Connectivity Complexity SaddleShell
open FiniteZero.Reciprocal (Index limit point_budget word_budget)
open Compile (pointQuery compile polynomial_length)

def width (n d : ℕ) := (2*n) * ((2*(2*d+4)+1).log2+1)

theorem component_bit_bound (n d : ℕ) :
    (2*(2*d+4)+1)^(2*n) ≤ 2^width n d := by
  rw [width,Nat.mul_comm (2*n),Nat.pow_mul 2]
  exact Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_log2_self) _

theorem width_mono {m n c d : ℕ} (a : m ≤ n) (b : c ≤ d) : width m c ≤ width n d := by
  unfold width
  apply Nat.mul_le_mul (Nat.mul_le_mul_left 2 a)
  apply Nat.succ_le_succ
  exact (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le (by omega)).trans (by omega))

theorem width_bound {n d L : ℕ} (h : 2*n + 3*d ≤ L) :
    width n d ≤ L * (L.log2+4) := by
  apply Nat.mul_le_mul (show 2*n ≤ L by omega)
  apply (Nat.log2_lt (by omega)).mpr
  have u : L < 2^(L.log2+1) := Nat.lt_log2_self
  have v : 1 < 2^(L.log2+1) := Nat.one_lt_two_pow (by omega)
  rw [show L.log2 + 4 = L.log2+1+3 by omega,Nat.pow_add _ (L.log2+1)]
  omega

theorem width_point (q : PointQuery) :
    let L := (Input.point q).encode.length
    width (q.space.dimension+(tests q.space.formula).length) (limit q.space.formula)
      ≤ L * (L.log2+4) := by
  have h := point_budget q
  simp only [Index,Fintype.card_sum,Fintype.card_fin] at h
  exact width_bound h

theorem width_word (x : Binary.File) (r : ContactPolicy) (s : Bool) :
    let d := (pointQuery x r s).space
    let L := (compile r s (Binary.code x)).length
    width (d.dimension+(tests d.formula).length) (limit d.formula) ≤ L * (L.log2+4) := by
  have h := word_budget x r s
  simp only [Index,Fintype.card_sum,Fintype.card_fin] at h
  exact width_bound h

theorem width_poly (r : ContactPolicy) (s : Bool) :
    ∃ b, PolynomialBound b ∧ ∀ x : Binary.File, let d := (pointQuery x r s).space
      width (d.dimension+(tests d.formula).length) (limit d.formula)
        ≤ b (Binary.code x).length := by
  obtain ⟨p,hp,h⟩ := polynomial_length r s
  refine ⟨_,hp.mul (hp.add (PolynomialBound.constant 4)),fun x => ?_⟩
  apply (width_word x r s).trans
  have a := h (Binary.code x)
  exact Nat.mul_le_mul a (Nat.add_le_add_right ((Nat.log2_le_self _).trans a) 4)

theorem component_poly (r : ContactPolicy) (s : Bool) :
    ∃ b, PolynomialBound b ∧ ∀ x : Binary.File, let d := (pointQuery x r s).space
      let ι := Index d.dimension d.formula
      (2*(2*limit d.formula+4)+1)^Fintype.card (ι ⊕ ι) ≤ 2^b (Binary.code x).length := by
  obtain ⟨b,hp,h⟩ := width_poly r s
  refine ⟨b,hp,fun x => ?_⟩
  simp only [Index,Fintype.card_sum,Fintype.card_fin,← two_mul]
  exact (component_bit_bound _ _).trans (Nat.pow_le_pow_right (by decide) (h x))

#print axioms component_poly
#print axioms component_bit_bound
#print axioms width_mono
#print axioms width_bound
#print axioms width_poly
end FiniteDrawing.Signs
