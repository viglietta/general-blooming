import TerminalSeam
import GridComplete

namespace SaddleMount.Strip.Terminal
open ExplicitNormal EffectivePlane PairedInteger

def loss (l g r : ℚ) := 6*l*(1+normSq l g r)^3 / margin l g r
def budget (a b c : Plane) (l : ℚ) (k : ℕ) :=
  k + (qcode (loss l (gamma a b c) (rho a b))).length
def bend (a b c : Plane) (l : ℚ) (k : ℕ) := out a b c l (budget a b c l k)
def actual (a b c : Plane) (l : ℚ) (k : ℕ) := tilt a b c l (budget a b c l k)

theorem length_cap (z : ℚ) : z ≤ 2^(qcode z).length := by
  have hr := abs_height (q_height (x:=z) le_rfl)
  exact_mod_cast (le_abs_self _).trans hr

theorem precision {a b c : Plane} {l : ℚ} (h : dot c.1 c.1 = 1)
    (d : det a b c ≠ 0) (hl : 0 < l) (k : ℕ) :
    let t := actual a b c l k
    0 < t ∧ t ≤ l ∧ l-t ≤ 1 / 2^k := by
  let g := gamma a b c
  let r := rho a b
  let m := margin l g r
  have hm : 0 < m := margin_pos hl (transverse h d)
  obtain ⟨_,p,q,e,_⟩ := controls h d hl (budget a b c l k)
  refine ⟨p,q,?_⟩
  have z := length_cap (loss l g r)
  rw [loss,div_le_iff₀ hm] at z
  apply le_of_mul_le_mul_right _ hm
  apply e.trans
  rw [budget,pow_add]
  apply (div_le_iff₀ (by positivity)).mpr
  apply z.trans
  change 2 ^ (qcode (loss l g r)).length * m ≤
    1 / (2:ℚ)^k * m * (2^k * 2 ^ (qcode (loss l g r)).length)
  exact le_of_eq (by field_simp)

theorem terminal {a b c : Plane} {l : ℚ} (h : dot c.1 c.1 = 1)
    (d : det a b c ≠ 0) (hl : 0 < l) (k : ℕ) :
    let e := bend a b c l k
    dot e.1 e.1 = 1 ∧ det a b e ≠ 0 ∧ det a c e ≠ 0 ∧ det b c e ≠ 0 ∧
    meet a b e = meet a b c ∧ (∀ s : ℚ, rear a b e s = rear a b c s) ∧
    ∃ u v : ℚ, 0 < u ∧ 0 < v ∧ v ≤ l ∧ l-v ≤ 1/2^k ∧ e = u • (c - v • (a-b)) := by
  obtain ⟨x,y,z,i,j,t⟩ := seam h d hl (budget a b c l k)
  obtain ⟨p,q,r⟩ := precision h d hl k
  exact ⟨x,y,z,i,j,t,_,_,(controls h d hl (budget a b c l k)).1,p,q,r,rfl⟩

#print axioms terminal
end SaddleMount.Strip.Terminal
