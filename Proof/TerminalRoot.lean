import QuantBisection
import StripJoint

namespace SaddleMount.Strip.Terminal
open ExplicitNormal EffectivePlane PairedInteger

def ceiling (q : ℚ) (k : ℕ) :=
  (1+q) * (Bisect.root (q/((1+q)*(1+q))) k + 1/2^k)

theorem ceiling_spec {q : ℚ} (h : 0 ≤ q) (k : ℕ) :
    let s := ceiling q k
    0 ≤ s ∧ s ≤ 2*(1+q) ∧ q ≤ s^2 ∧ s^2-q ≤ 3*(1+q)^2/2^k := by
  let x := Real.sqrt (q:ℝ)
  let u := 1+(q:ℝ)
  have hp : (0:ℝ) ≤ q := by exact_mod_cast h
  have wp : 0 < u := by unfold u; positivity
  have xp : 0 ≤ x := Real.sqrt_nonneg _
  have xs : x^2 = q := Real.sq_sqrt hp
  have xu : x ≤ u := by unfold u; nlinarith [sq_nonneg (x-1)]
  have l := Bisect.bounds (q:=q/((1+q)*(1+q))) (x:=x/u) (by positivity)
    ((div_le_one wp).mpr xu) (by rw [div_pow,xs,sq u]; simp [u]) k
  let s := (ceiling q k:ℝ)
  have es : s = u * ((Bisect.root (q/((1+q)*(1+q))) k:ℝ)+step k) := by
    unfold s ceiling u step
    push_cast
    rfl
  have low : x ≤ s := by rw [es,mul_comm]; exact (div_le_iff₀ wp).mp l.2
  have high : s-x ≤ u * step k := by
    rw [es]
    linarith only [(le_div_iff₀ wp).mp l.1]
  have small : s ≤ 2*u := by
    linarith only [high,xu,mul_le_of_le_one_right wp.le (step_small k)]
  have bound : s^2 - (q:ℝ) ≤ 3*u^2/2^k := by
    rw [←xs, sq_sub_sq]
    have z := mul_le_mul high (show s+x ≤ 3*u by linarith only [small,xu])
      (by linarith only [xp,low]) (mul_nonneg wp.le (step_pos k).le)
    unfold step at z
    rw [mul_comm (s+x)]
    exact z.trans_eq (by ring)
  have sr : 0 ≤ s := xp.trans low
  have sqr : (q:ℝ) ≤ s^2 := xs ▸ pow_le_pow_left₀ xp low 2
  dsimp only [s,u] at sr small sqr bound
  exact_mod_cast And.intro sr (And.intro small (And.intro sqr bound))

#print axioms ceiling_spec
end SaddleMount.Strip.Terminal
