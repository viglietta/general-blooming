import RadicalApprox

noncomputable section
namespace PairedInteger.Radical
open Complexity (Word)
open ConvexUnfolding FreeNet.BitGrid
open SaddleMount.EffectivePlane SaddleMount.TrianglePair.Approx.Quant
open FiniteDrawing.Compile.Serial (Computes)
variable {X : Type} {s : X → Word} {f g : X → ℝ}


def tiny (k : ℕ) := (1:ℚ)/2^k

theorem tiny_eq (k : ℕ) : (tiny k:ℝ) = step k := by simp [tiny,step]

theorem detect {a x : ℝ} {k : ℕ} (h : x ≠ 0 → step k ≤ |x|)
    (e : |a-x| ≤ step (k+2)) : |a| < step (k+1) ↔ x = 0 := by
  rw [show k+2=k+1+1 by rfl,halve,halve] at e
  rw [halve]
  constructor
  · intro l
    by_contra z
    have m := abs_add_le (x-a) a
    rw [sub_add_cancel,abs_sub_comm] at m
    linarith only [step_pos k,m,h z,e,l]
  · rintro rfl
    rw [sub_zero] at e
    linarith only [step_pos k,e]

theorem invert_error {a x : ℝ} {n k : ℕ} (h : x ≠ 0 → step k ≤ |x|)
    (e : |a-x| ≤ step (n+k+(k+2))) :
    |(if |a| < step (k+1) then 0 else a⁻¹) - x⁻¹| ≤ step n := by
  have d := detect h (e.trans (step_down (Nat.le_add_left _ _)))
  by_cases z : x = 0
  · rw [ite_eq_left (d.mpr z),z,inv_zero,sub_zero,abs_zero]
    exact (step_pos _).le
  have k₁ := not_lt.mp (mt d.mp z)
  have p := (step_pos _).trans_le k₁
  have v := abs_pos.mp p
  rw [ite_eq_right (mt d.mp z),show a⁻¹-x⁻¹=(x-a)/(x*a) by field_simp,
    abs_div,abs_sub_comm,abs_mul,div_le_iff₀ (mul_pos (abs_pos.mpr z) p)]
  rw [step_split,step_split,mul_assoc] at e
  exact e.trans (mul_le_mul_of_nonneg_left (mul_le_mul (h z)
    ((step_down (show k+1 ≤ k+2 by omega)).trans k₁) (step_pos _).le (abs_nonneg _))
      (step_pos _).le)

theorem readTiny {n : X → ℕ} (h : Tally s n) : Q s (fun i => tiny (n i)) :=
  (Q.const s 1).div h.binaryPower

theorem Approx.inv (u : Approx s f) (v : Tower s f) :
    Approx s (fun i => (f i)⁻¹) := by
  obtain ⟨k,r,z⟩ := v.separated
  intro n h
  obtain ⟨a,p,t⟩ := u ((h.add r).add (r.add (Tally.const s 2)))
  have g := p.abs.lt (readTiny (r.add (Tally.const s 1)))
  refine ⟨_,Q.ite g (Q.const s 0) p.inv,fun i => ?_⟩
  have l : |a i| < tiny (k i+1) ↔ |(a i:ℝ)| < step (k i+1) := by
    rw [←tiny_eq]
    exact_mod_cast Iff.rfl
  simp only [apply_ite (fun q : ℚ => (q:ℝ)),Rat.cast_zero,Rat.cast_inv,l]
  exact invert_error (n:=n i) (k:=k i) (z i) (t i)

theorem Approx.recognize (u : Approx s f) (v : Tower s f) :
    ∃ p : X → Bool, Computes s (fun i => [p i]) ∧ ∀ i, p i = true ↔ f i = 0 := by
  obtain ⟨k,r,z⟩ := v.separated
  obtain ⟨a,q,e⟩ := u (r.add (Tally.const s 2))
  refine ⟨_,q.abs.lt (readTiny (r.add (Tally.const s 1))),fun i => ?_⟩
  rw [decide_eq_true_eq,←detect (x:=f i) (a:=a i) (k:=k i) (z i) (e i),←tiny_eq]
  exact_mod_cast Iff.rfl

#print axioms Approx.inv
#print axioms Approx.recognize
end PairedInteger.Radical
end
