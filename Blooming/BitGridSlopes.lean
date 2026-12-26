import BitGridHeight

namespace FreeNet.BitGrid
open SaddleKin
variable {E F : Type} [Fintype E] [Fintype F]

def count (E F : Type) [Fintype E] [Fintype F] := Fintype.card (L E) + Fintype.card (R F)

theorem pin_count : Fintype.card (Pin E F) = count E F := by simp [Pin,count]

theorem ix_le (i : Pin E F) : ix i ≤ count E F := by
  cases i with
  | inl l => exact (num_range l).2.trans (Nat.le_add_right _ _)
  | inr k => exact (num_range k).2.trans (Nat.le_add_left _ _)

theorem index_height {t k : ℕ} (h : k ≤ t) : Height (t+20) k :=
  Height.natural _ ((h.trans (Nat.le_add_right _ 20)).trans (Nat.lt_two_pow_self).le)

theorem size_height : Height (count E F+20) (size E F) := by
  let t := count E F
  have hm : 1000000*(t+1) ≤ 2^(t+20) := by
    rw [pow_add,mul_comm (2^t)]
    exact Nat.mul_le_mul (by decide) (Nat.lt_two_pow_self)
  have eq : size E F = ((1000000*(t+1):ℕ):ℝ) := by
    simp only [size,t,count]
    push_cast
    rfl
  rw [eq]
  exact Height.natural _ hm

theorem rho_height : Height (count E F+20) (rho E F) := by
  change Height _ (1 / size E F)
  rw [one_div]
  exact size_height.inv

def stepCost (b : ℕ) := 154*b+12
def maxCost (t : ℕ) := stepCost (t+20)*(t+1)

theorem intercept_height {b : ℕ} {r i m : ℝ} (hr : Height b r) (hi : Height b i)
    (hm : Height (b*3) m) :
    Height (56*b+4) (chartI (2*r^20) m (r^10) i) := by
  have a := (Height.two.mul (hr.pow 20)).mul hi
  exact ((hi.add (a.mul hm)).div (Height.one.sub (a.mul (hr.pow 10)))).mono (by omega)

theorem slopes_height {b : ℕ} {r : ℝ} (hr : Height b r) {I : ℕ → ℝ} (j : ℕ)
    (hi : ∀ i ≤ j, Height b (i:ℝ)) (hc : ∀ i ≤ j, Height (56*b+4) (I i)) :
    Height (stepCost b*j) (slopes (1/r) (1/r^40) I j) := by
  induction j with
  | zero => exact Height.zero.mono (Nat.zero_le _)
  | succ j ih =>
    cases j with
    | zero => exact Height.zero.mono (Nat.zero_le _)
    | succ k =>
      rw [slopes]
      have prev := ih (fun i h => hi i (by omega)) (fun i h => hc i (by omega))
      have num := (hc (k+2) le_rfl).sub (hc (k+1) (by omega))
      have den : Height (42*b+2) (stop (1/r) (1/r^40) ((k:ℝ)+1)) :=
        ((Height.one.div (hr.pow 40)).mul
          (Height.one.add (((hi k (by omega)).add Height.one).div
            (Height.one.div hr)))).mono (by omega)
      apply (prev.add (num.div den)).mono
      rw [Nat.mul_succ (stepCost b) (k+1)]
      unfold stepCost
      omega

theorem axis_data {r : ℝ} (s : SaddleMount.Pair.Small r) (d : Side)
    {t : ℕ} (hr : Height (t+20) r) (k : ℕ) (hk : k ≤ t) :
    Height (maxCost t) ((d.mount (Bridge.scale s)).I k) ∧
      Height (maxCost t) ((d.mount (Bridge.scale s)).A k) := by
  have i (j : ℕ) (hj : j ≤ k) := index_height (hj.trans hk)
  have m : Height ((t+20)*3) (d.base (1/r^3)) := by
    have a := (Height.one.div (hr.pow 3)).mono (show 0+(t+20)*3 ≤ (t+20)*3 by omega)
    cases d
    · exact a
    · exact a.neg
  have c (j : ℕ) (hj : j ≤ k) := intercept_height hr (i j hj) m
  constructor
  · apply (c k le_rfl).mono
    rw [maxCost,Nat.mul_succ (stepCost (t+20)) t]
    unfold stepCost
    omega
  · exact (slopes_height hr k i c).mono (Nat.mul_le_mul_left _ (by omega))

noncomputable def slopeAt (i : Pin E F) := ((side i).mount (sc E F)).A (ix i)
noncomputable def interceptAt (i : Pin E F) := ((side i).mount (sc E F)).I (ix i)

theorem data (i : Pin E F) :
    Height (maxCost (count E F)) (interceptAt i) ∧ Height (maxCost (count E F)) (slopeAt i) :=
  axis_data (tiny E F) (side i) rho_height _ (ix_le i)

theorem short (t : ℕ) : t+20 ≤ maxCost t := by
  rw [maxCost,Nat.mul_succ (stepCost (t+20)) t]
  unfold stepCost
  omega

theorem scalar : Height (maxCost (count E F)) (rig E F).r :=
  rho_height.mono (short _)

theorem index (i : Pin E F) : Height (maxCost (count E F)) (ix i) :=
  (index_height (ix_le i)).mono (short _)

theorem slope_grid :
    Grid (slopeAt : Pin E F → ℝ) (count E F * maxCost (count E F)) := by
  simpa only [pin_count] using common (fun i : Pin E F => (data i).2)

noncomputable def pairAt (p : Pin E F × Bool) :=
  if p.2 then slopeAt p.1 else interceptAt p.1

theorem hinge_grid :
    Grid (pairAt : Pin E F × Bool → ℝ) (count E F * 2 * maxCost (count E F)) := by
  have h (i : Pin E F × Bool) : Height (maxCost (count E F)) (pairAt i) := by
    unfold pairAt
    split
    · exact (data _).2
    · exact (data _).1
  simpa [count] using common h

end FreeNet.BitGrid
#print axioms FreeNet.BitGrid.hinge_grid
