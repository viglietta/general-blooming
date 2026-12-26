import TerminalSlope

namespace SaddleMount.Strip.Terminal
open ExplicitNormal EffectivePlane

def mass (l g r s : ℚ) := (1+s-l*g)^2 + margin l g r
def gamma (a b c : Plane) := dot c.1 (a.1-b.1)
def rho (a b : Plane) := dot (a.1-b.1) (a.1-b.1)
def pivot (a b c : Plane) (l : ℚ) (k : ℕ) := ceiling (normSq l (gamma a b c) (rho a b)) k
def factor (a b c : Plane) (l : ℚ) (k : ℕ) :=
  let s := pivot a b c l k
  divi l (rho a b) s / mass l (gamma a b c) (rho a b) s
def tilt (a b c : Plane) (l : ℚ) (k : ℕ) := slope l (gamma a b c) (rho a b) (pivot a b c l k)
def out (a b c : Plane) (l : ℚ) (k : ℕ) :=
  factor a b c l k • (c - tilt a b c l k • (a-b))

theorem square (l g r s : ℚ) :
    divi l r s ^ 2 - 2 * divi l r s * numerator l g s * g +
    numerator l g s ^ 2 * r = mass l g r s ^ 2 := by
  unfold divi numerator mass margin normSq
  ring

theorem spread (p q : V) (u v : ℚ) :
    dot (u • (p-v • q)) (u • (p-v • q)) =
      u^2*(dot p p - 2*v*dot p q + v^2*dot q q) := by
  simp [dot]
  ring

theorem perpendicular_component {n w : V} (h : dot n n = 1) :
    dot (w - dot n w • n) (w - dot n w • n) = dot w w - dot n w ^ 2 := by
  rw [dot_sub,dot_scale,dot_comm w,dot_sub,dot_scale,
    dot_comm n (w-_),dot_sub,dot_scale,h,dot_comm w n]
  ring

variable {a b c : Plane} {l : ℚ}

theorem transverse (h : dot c.1 c.1 = 1) (d : det a b c ≠ 0) :
    gamma a b c ^ 2 < rho a b := by
  have v : a.1-b.1 - dot c.1 (a.1-b.1) • c.1 ≠ 0 := by
    intro e
    have eq := sub_eq_iff_eq_add.mp (sub_eq_zero.mp e)
    apply d
    rw [det,eq]
    generalize dot c.1 (a.1-b.1) = u
    simp [cross,dot]
    ring
  have e := positive v
  rw [perpendicular_component h] at e
  exact sub_pos.mp e

theorem controls (h : dot c.1 c.1 = 1) (d : det a b c ≠ 0) (hl : 0 < l) (k : ℕ) :
    let u := gamma a b c
    let r := rho a b
    let t := tilt a b c l k
    0 < factor a b c l k ∧ 0 < t ∧ t ≤ l ∧
      (l-t) * margin l u r ≤ 6*l*(1+normSq l u r)^3 / 2^k ∧
      dot (out a b c l k).1 (out a b c l k).1 = 1 := by
  have z := transverse h d
  let g := gamma a b c
  let r := rho a b
  let s := pivot a b c l k
  have w : 0 < mass l g r s := add_pos_of_nonneg_of_pos (sq_nonneg _) (margin_pos hl z)
  obtain ⟨_,j,v,r₁,r₂⟩ := estimate hl z k
  have u : 0 < divi l r s := j
  refine ⟨div_pos u w,v,r₁,r₂,?_⟩
  simp only [out,Prod.smul_fst,Prod.fst_sub]
  rw [spread,h]
  change (divi l r s / mass l g r s)^2 *
    (1-2*(numerator l g s / divi l r s)*g+(numerator l g s / divi l r s)^2*r) = 1
  field_simp
  linarith only [square l g r s]

#print axioms controls
end SaddleMount.Strip.Terminal
