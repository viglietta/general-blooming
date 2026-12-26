import SolverSampleFork

noncomputable section
namespace TriangleTree.FanSample.Junction
set_option maxHeartbeats 500000
variable {e a b c u t p q f g x y : ℝ}

structure Schedule (e f g x y : ℝ) : Prop where
  low : -30*e ≤ f
  high : f ≤ 2
  order : g-50*e ≤ f
  first : f ≤ 0 → 1/2 ≤ x
  second : y ≤ 2

theorem Schedule.ratio (s : Schedule e f g x y) (lo : f ≤ 0) (P : 0 ≤ p) (Q : 0 ≤ q)
    (d : p*x = q*y) : p ≤ 4*q := by
  linarith only [d,mul_le_mul_of_nonneg_left (s.first lo) P,
    mul_le_mul_of_nonneg_left s.second Q]

theorem loss {h : ℝ} (s : Schedule e f g x y) (E : 0 ≤ e) (H : 0 ≤ h)
    (P : 0 ≤ p) (Q : 0 ≤ q) (l : q ≤ 4*h) (v : q-p ≤ 10*e*h) (d : p*x = q*y) :
    -700*e*h ≤ p*f-q*g := by
  have b := mul_le_mul_of_nonneg_left s.order Q
  have k := mul_le_mul_of_nonneg_left l E
  have a := mul_nonneg E H
  rcases le_total f 0 with lo|hi
  · linarith only [a,b,k,mul_le_mul_of_nonneg_left (s.ratio lo P Q d) E,
      mul_le_mul_of_nonneg_left s.low P,mul_nonpos_of_nonneg_of_nonpos Q lo]
  have m := mul_le_mul_of_nonneg_right v hi
  linarith only [a,b,k,m,mul_le_mul_of_nonneg_left s.high a]

theorem joint {k : ℝ} (i : Slice e b c t p) (j : Slice e a u t q)
    (order : u ≤ b) (large : 1 ≤ u) (pos : 0 ≤ e) (small : e ≤ 1/2)
    (speed : 700*e < k) (s : Schedule e f g x y)
    (depth : p*x = q*y) (separation : k*(u-t) ≤ q*g-p*f) :
    t = u ∧ b = u ∧ p = 0 ∧ q = 0 := by
  obtain ⟨H,P,Q,l,v⟩ := difference i j order large pos small
  have l₀ := loss s pos H P Q l v depth
  have z : t = u := by
    rcases H.eq_or_lt with h|h
    · linarith only [h]
    linarith only [separation,l₀,mul_lt_mul_of_pos_right speed h]
  have zq : q = 0 := by linarith only [l,Q,z]
  have zp : p = 0 := by
    rcases le_or_gt f 0 with h|h
    · linarith only [s.ratio h P Q depth,zq,P]
    have d : p*f ≤ 0 := by
      rw [zq,zero_mul,z,sub_self,mul_zero] at separation
      linarith only [separation]
    by_contra h₀
    exact (mul_pos (P.lt_of_ne (Ne.symm h₀)) h).not_ge d
  have w := (i.zero small zp).1
  exact ⟨z,le_antisymm (w.trans_eq z) order,zp,zq⟩

#print axioms joint
end TriangleTree.FanSample.Junction
