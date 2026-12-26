import TerminalRoot

namespace SaddleMount.Strip.Terminal
open ExplicitNormal EffectivePlane PairedInteger

def normSq (l g r : ℚ) := 1-2*l*g+l^2*r
def margin (l g r : ℚ) := normSq l g r - (1-l*g)^2
def divi (l r s : ℚ) := (1+s)^2 - l^2*r
def numerator (l g s : ℚ) := 2*l*(1+s-l*g)
def slope (l g r s : ℚ) := numerator l g s / divi l r s

theorem margin_pos {l g r : ℚ} (hl : 0 < l) (h : g^2 < r) : 0 < margin l g r := by
  have t : margin l g r = l^2 * (r-g^2) := by unfold margin normSq; ring
  rw [t]
  exact mul_pos (sq_pos_of_pos hl) (sub_pos.mpr h)

theorem estimate {l g r : ℚ} (hl : 0 < l) (h : g^2 < r) (k : ℕ) :
    let q := normSq l g r
    let s := ceiling q k
    0 ≤ s ∧ 0 < divi l r s ∧ 0 < slope l g r s ∧ slope l g r s ≤ l ∧
    (l - slope l g r s) * margin l g r ≤ 6*l*(1+q)^3 / 2^k := by
  let q := normSq l g r
  let s := ceiling q k
  have pos := margin_pos hl h
  have sq : (1-l*g)^2 < q := sub_pos.mp pos
  have qp := (sq_nonneg _).trans sq.le
  obtain ⟨sn,sm,ss,sz⟩ := ceiling_spec qp k
  have hi : (1-l*g)^2 < s^2 := sq.trans_le ss
  have x : -(1-l*g) < s := by nlinarith only [sn,hi]
  have y : 1-l*g < s := by nlinarith only [sn,hi]
  have eq : divi l r s = s^2-q + 2*(s+(1-l*g)) := by unfold divi q normSq; ring
  have dn : 0 < divi l r s := by rw [eq]; linarith only [ss,x]
  have num : 0 < numerator l g s := mul_pos (by positivity) (by linarith only [x])
  have t : l-slope l g r s = l*(s^2-q)/divi l r s := by
    unfold slope
    field_simp
    unfold divi numerator q normSq
    ring
  have aux : margin l g r ≤ 2*(1+q) * divi l r s := by
    calc
      margin l g r ≤ (s-(1-l*g))*(s+(1-l*g)) := by
        change q - (1-l*g)^2 ≤ _
        linarith only [ss]
      _ ≤ (4*(1+q))*(s+(1-l*g)) :=
        mul_le_mul_of_nonneg_right (by linarith only [x,sm]) (by linarith only [x])
      _ = 2*(1+q)*(2*(s+(1-l*g))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [ss,eq]) (by positivity)
  have e : 0 ≤ l - slope l g r s := by
    rw [t]
    exact div_nonneg (mul_nonneg hl.le (sub_nonneg.mpr ss)) dn.le
  refine ⟨sn,dn,div_pos num dn,sub_nonneg.mp e,?_⟩
  apply (mul_le_mul_of_nonneg_left aux e).trans
  rw [t]
  calc
    _ = l*(s^2-q)*(2*(1+q)) := by field_simp
    _ ≤ l*(3*(1+q)^2/2^k)*(2*(1+q)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sz hl.le) (by positivity)
    _ = _ := by ring

#print axioms estimate
end SaddleMount.Strip.Terminal
