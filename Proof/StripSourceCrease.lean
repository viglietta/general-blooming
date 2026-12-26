import StripSourceDesign
import StripSourceTime

noncomputable section
namespace SaddleMount.Strip.Source
open FreeNet.Distributed.Twelve SaddleShell SaddleShell.DividerMotion Real

def crease (k : ℕ) : ℚ := 2^(2*k)
def included (r : ℚ) := arccos ((1-(r:ℝ)^2)/((r:ℝ)^2+1))

theorem crease_large (k : ℕ) : 1 ≤ crease k := one_le_pow₀ (by norm_num)
theorem crease_square (k : ℕ) : 1 ≤ (crease k)^2 := one_le_pow₀ (crease_large k)

theorem included_spec {r : ℚ} (h : 1 ≤ r) :
    Initial (included r) ∧ cos (included r) = (1-(r:ℝ)^2)/((r:ℝ)^2+1) ∧
    sin (included r) = 2*(r:ℝ)/((r:ℝ)^2+1) ∧ inset (included r) 1 1 = 1/(r:ℝ) := by
  have t : 1 ≤ (r:ℝ) := by exact_mod_cast h
  have p : 0 < (r:ℝ) := zero_lt_one.trans_le t
  have d : 0 < (r:ℝ)^2+1 := by positivity
  have neg : (1-(r:ℝ)^2)/((r:ℝ)^2+1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (one_le_pow₀ t)) d.le
  have c : cos (included r) = (1-(r:ℝ)^2)/((r:ℝ)^2+1) :=
    cos_arccos ((le_div_iff₀ d).mpr (by linarith)) (neg.trans zero_le_one)
  have e : sin (included r) = 2*(r:ℝ)/((r:ℝ)^2+1) := by
    rw [included,sin_arccos,show 1-((1-(r:ℝ)^2)/((r:ℝ)^2+1))^2 =
      (2*(r:ℝ)/((r:ℝ)^2+1))^2 by field_simp; ring,Real.sqrt_sq (by positivity)]
  refine ⟨⟨?_,?_⟩,c,e,?_⟩
  · have u := arccos_le_arccos neg
    rw [arccos_zero] at u
    unfold included
    linarith only [u,pi_pos]
  · refine lt_of_le_of_ne (arccos_le_pi _) ?_
    intro q
    rw [q,sin_pi] at e
    exact (show 0 < 2*(r:ℝ)/((r:ℝ)^2+1) by positivity).ne e
  · rw [inset,c,e]
    field_simp
    ring

theorem crease_tiny (n j : ℕ) :
    let k := shellBits n j
    0 < sin (included (crease k)) ∧ sin (included (crease k)) <
      levels (sourceRadius n) (boardWidth n) 0 / 2 := by
  intro k
  rw [(included_spec (crease_large k)).2.2.1,levels,pow_zero,mul_one]
  have r : 0 < (crease k:ℝ) := by exact_mod_cast zero_lt_one.trans_le (crease_large k)
  refine ⟨by positivity,lt_trans (b:=2/(crease k:ℝ)) ?_ ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) r]
    linarith
  · have q : 2+sourceBits n*45 < 2*k := by
      have b : 1 ≤ sourceBits n := by unfold sourceBits; omega
      unfold k shellBits
      omega
    have m := pow_lt_pow_right₀ (show (1:ℝ) < 2 by norm_num) q
    rw [pow_add,pow_mul] at m
    rw [sourceRadius,tolerance,crease,one_div,inv_pow,div_lt_div_iff₀ (by positivity) (by norm_num)]
    push_cast
    rw [←div_eq_inv_mul,lt_div_iff₀ (by positivity)]
    linarith only [m]

theorem crease_room {k : ℕ} (hk : 1 ≤ k) :
    4*(span (parameter k):ℝ) < inset (included (crease k)) 1 1 := by
  have r : 0 < (crease k:ℝ) := by exact_mod_cast zero_lt_one.trans_le (crease_large k)
  have h : (2:ℚ) ≤ parameter k := by linarith [parameter_large k]
  have t : 0 < (parameter k:ℝ) := by exact_mod_cast (by linarith : (0:ℚ) < parameter k)
  have m : 16*(crease k:ℝ) < (parameter k:ℝ) := by
    rw [crease,parameter]; push_cast
    rw [show (16:ℝ) = 2^4 by norm_num,←pow_add]
    exact pow_lt_pow_right₀ (by norm_num) (by omega)
  have u : (span (parameter k):ℝ) ≤ 4/(parameter k:ℝ) := by exact_mod_cast (span_bounds h).2
  rw [(included_spec (crease_large k)).2.2.2]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left u (by norm_num))
  rw [←mul_div_assoc,div_lt_div_iff₀ t r]
  linarith only [m]

theorem crease_controls (n j : ℕ) :
    let k := shellBits n j
    let ψ := included (crease k)
    let S := (span (parameter k):ℝ)
    Initial ψ ∧ 0 < sin ψ ∧ sin ψ < levels (sourceRadius n) (boardWidth n) 0 / 2 ∧
    ∃ μ : ℝ, μ ∈ Set.Ioo (0:ℝ) (1/100) ∧ μ < tolerance k ∧
      width μ = S ∧ depth μ = S^2 ∧
      ∀ z : ℝ, S/2 < z → z < 3*S/2 →
        width μ * μ / 3 < z ∧ |z| ≤ 3*μ^10/μ ∧ tilt z (depth μ) < arctan (2*S) ∧
        2*depth μ^2 < z * inset ψ (depth μ) (depth μ) := by
  intro k ψ S
  have b : 7 ≤ k := by unfold k shellBits sourceBits; omega
  have e : tolerance k ≤ 1/100 :=
    one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num : (100:ℝ) ≤ 2^7)
      (pow_le_pow_right₀ (by norm_num) b))
  obtain ⟨μ,l,t,w,d⟩ := Strip.scale k
  rw [one_div,inv_pow,←one_div] at t
  have h : μ ∈ Set.Ioo (0:ℝ) (1/100) := ⟨l,t.trans_le e⟩
  refine ⟨(included_spec (crease_large k)).1,(crease_tiny n j).1,(crease_tiny n j).2,
    μ,h,t,w,?_,?_⟩
  · rw [depth,w]
  · intro z i u
    change width μ = S at w
    rw [←w] at i u ⊢
    exact controls h i u le_rfl (w.symm ▸ crease_room (by omega : 1 ≤ k))

#print axioms crease_controls
end SaddleMount.Strip.Source
end

namespace PairedInteger
open SaddleMount.Strip.Source
variable {X : Type} {s : X → Complexity.Word} {n : X → ℕ}

theorem Tally.crease (h : Tally s n) : Q s (fun i => SaddleMount.Strip.Source.crease (n i)) :=
  ((Tally.const s 2).mul h).binaryPower

#print axioms Tally.crease
end PairedInteger
