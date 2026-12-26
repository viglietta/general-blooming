import ApproxMeet
import QuantEdge

noncomputable section
namespace SaddleMount.TrianglePair.Approx.Quant
open ExplicitNormal EffectivePlane

theorem scale_lower {x y : R} {s : ℝ} {m : ℕ}
    (u : len (s • crossR x y) = 1)
    (ex : len x ≤ (2:ℝ)^(2*m)) (ey : len y ≤ (2:ℝ)^(2*m)) :
    step (2*m) ≤ |s| := by
  have cross : len (crossR x y) ≤ ((2:ℝ)^(2*m))^2 := by
    have h : len (crossR x y) ≤ len x * len y := by
      unfold len
      rw [Initial.lagrange,show inner y x = inner x y by unfold inner; ring]
      exact sub_le_self _ (mul_self_nonneg _)
    rw [sq]
    exact h.trans (mul_le_mul ex ey (nonneg y) (by positivity))
  rw [len_smul] at u
  have h := mul_le_mul_of_nonneg_left cross (sq_nonneg s)
  rw [u,← sq_abs s,← mul_pow] at h
  unfold step
  rw [div_le_iff₀ (by positivity)]
  have g : 0 ≤ |s| * 2^(2*m) := by positivity
  nlinarith only [g,h]

theorem directions {a b c d : R} {m p : ℕ}
    (ea : len a ≤ (2:ℝ)^(2*m)) (eb : len b ≤ (2:ℝ)^(2*m))
    (ec : len c ≤ (2:ℝ)^(2*m)) (ed : len d ≤ (2:ℝ)^(2*m))
    (h : step (3*p) ≤ |triple a b c|) (k : step (3*p) ≤ |triple a b d|) :
    ∃ u v w : R, len u = 1 ∧ len v = 1 ∧ len w = 1 ∧
      inner a u = 0 ∧ inner b u = 0 ∧ inner a v = 0 ∧ inner c v = 0 ∧
      inner b w = 0 ∧ inner d w = 0 ∧ step (6*m+6*p) ≤ |triple u v w| := by
  have t : triple (crossR a b) (crossR a c) (crossR b d) ≠ 0 := by
    rw [target_determinant]
    exact mul_ne_zero (abs_pos.mp ((step_pos _).trans_le h)) (abs_pos.mp ((step_pos _).trans_le k))
  have e : crossR a b ≠ 0 := by
    intro eq
    apply t
    rw [eq]
    simp [triple,inner]
  have f : crossR a c ≠ 0 := by
    intro eq
    apply t
    rw [eq]
    simp [triple,crossR,inner]
  have g : crossR b d ≠ 0 := by
    intro eq
    apply t
    rw [eq]
    simp [triple,crossR,inner]
  obtain ⟨i,hi,ui⟩ := scale_unit e
  obtain ⟨j,hj,uj⟩ := scale_unit f
  obtain ⟨l,hl,ul⟩ := scale_unit g
  refine ⟨_,_,_,ui,uj,ul,(perpendicular a b i).1,(perpendicular a b i).2,
    (perpendicular a c j).1,(perpendicular a c j).2,
    (perpendicular b d l).1,(perpendicular b d l).2,?_⟩
  rw [triple_scale,target_determinant,abs_mul,abs_mul,abs_mul,abs_mul,
    show 6*m+6*p = (2*m+2*m+2*m)+(3*p+3*p) by omega,
    step_split,step_split (2*m+2*m) (2*m),step_split (2*m) (2*m),step_split (3*p) (3*p)]
  have l1 := scale_lower ui ea eb
  have l2 := scale_lower uj ea ec
  have l3 := scale_lower ul eb ed
  have mul {x y z w : ℝ} (a : x ≤ |y|) (b : z ≤ |w|) (c : 0 ≤ z) :
      x*z ≤ |y| * |w| := mul_le_mul a b c (abs_nonneg _)
  have v := mul_le_mul (mul l1 l2 (step_pos _).le) l3 (step_pos _).le (by positivity)
  exact mul_le_mul v (mul h k (step_pos _).le) (mul_nonneg (step_pos _).le (step_pos _).le) (by positivity)

#print axioms directions
end SaddleMount.TrianglePair.Approx.Quant
end
