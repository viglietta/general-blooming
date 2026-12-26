import SolverShellShiftModel

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Rational
open BitGrid DividerSpine SaddleMount
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512

def base (b : ℕ) := bits b + b + 1000
def budget (b : ℕ) := base b * (b+1)
variable {b i j : ℕ} {r s : ℝ}

theorem base_ge (b : ℕ) : b + 1000 ≤ base b := by unfold base; omega
theorem room (b : ℕ) : base b ≤ budget b :=
  Nat.le_mul_of_pos_right _ (by omega)

theorem radius (b : ℕ) : Height (base b) (front b) := by
  exact (Height.one.div (Height.two.pow (bits b))).mono (by unfold base; omega)

theorem arm (b : ℕ) : Height (base b) (lever b) :=
  (Height.two.pow (4+b)).mono (by unfold base; omega)

theorem index (h : i ≤ b) : Height (base b) (i:ℝ) :=
  Height.natural _ ((h.trans (by have := base_ge b; omega)).trans Nat.lt_two_pow_self.le)

theorem step_pitch (h : i ≤ b) : Height (20*base b) (pitch i) := by
  have := base_ge b
  exact (Height.one.div ((Height.numeral 1000).mul ((Height.numeral 16).pow i))).mono (by omega)

theorem step_center (h : i ≤ b) : Height (50*base b) (center i) := by
  have := base_ge b
  have a := (Height.numeral 16).div (Height.numeral 15)
  exact (Height.one.add (a.mul ((step_pitch (Nat.zero_le b)).sub (step_pitch h)))).mono (by omega)

theorem step_mid (h : i ≤ b) : Height (80*base b) (mid i) := by
  have := base_ge b
  exact ((step_center h).add ((step_pitch h).div Height.two)).mono (by omega)

theorem aim (hr : Height (base b) r) (hs : Height 0 s) (h : i ≤ b) :
    Height (70*base b) (interceptAt r s i) := by
  have := base_ge b
  have m := (index h).add Height.one
  have a := (Height.two.mul (hr.pow 20)).mul m
  have w := hs.mul (Height.one.div (hr.pow 3))
  exact ((m.add (a.mul w)).div (Height.one.sub (a.mul (hr.pow 10)))).mono (by omega)

theorem increment (hr : Height (base b) r) (hs : Height 0 s) (h : i+1 ≤ b) :
    Height (230*base b) (step (interceptAt r s) i) := by
  have := base_ge b
  have e : i ≤ b := by omega
  exact (((aim hr hs h).sub (aim hr hs e)).div (step_mid e)).mono (by omega)

theorem cumulative (hr : Height (base b) r) (hs : Height 0 s) (h : i ≤ b) :
    Height (231*base b*i) (slope (interceptAt r s) i) := by
  have := base_ge b
  induction i with
  | zero => exact Height.zero.mono (Nat.zero_le _)
  | succ i ih =>
    rw [slope,Nat.mul_succ]
    exact ((ih (by omega)).add (increment hr hs h)).mono (by omega)

theorem rail_slope (hr : Height (base b) r) (hs : Height 0 s) (h : i ≤ b) :
    Height (231*budget b) (slope (interceptAt r s) i) := by
  refine (cumulative hr hs h).mono ?_
  rw [budget,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))

theorem level_cost (hr : Height (base b) r) {D : ℝ} (hd : Height (base b) D)
    (h : i ≤ 2*b) : Height (50*budget b) (levels r D i) := by
  have u := base_ge b
  have a : Height (2*base b) (1000*D) := ((Height.numeral 1000).mul hd).mono (by omega)
  refine ((hr.pow 45).mul (a.pow i)).mono ?_
  have v := Nat.mul_le_mul_left (2*base b) h
  unfold budget
  nlinarith only [v,Nat.zero_le (base b*b),Nat.zero_le (base b)]

structure RailBound (c : ℕ) (R : Rail r) : Prop where
  sign : Height c R.s
  idx : Height c R.i
  origin : Height c R.I
  slope : Height c R.A
  center : Height c R.u

theorem rail_bound {N : ℕ} (S : Space r N) {s : ℝ} (sign : s*s = 1) (hi : 1 ≤ i) (hn : i ≤ N)
    (hr : Height (base b) r) (hs : Height 0 s) (h : i ≤ b) :
    RailBound (300*budget b) (S.rail sign i hi hn) := by
  have e : i-1 ≤ b := by omega
  have u := room b
  refine ⟨hs.mono (Nat.zero_le _),(index h).mono (by omega),(aim hr hs e).mono (by omega),?_,
    (step_center e).mono (by omega)⟩
  exact ((rail_slope hr hs e).div (Height.one.div (hr.pow 40))).mono (by omega)

#print axioms rail_bound
#print axioms level_cost
end FreeNet.Distributed.Twelve.ShellScale.Rational
