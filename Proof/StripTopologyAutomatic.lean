import SolverShellShiftBudget
import StripTopologyGood

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.Strip.Source (explicit_scale)
open SaddleShell.DividerMotion
open scoped Classical
set_option maxHeartbeats 240000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m}
open SaddleShell Real Set
open ShellScale (tiny tiny_pos tiny_anti tiny_le_one)
open ShiftChain

namespace Automatic
variable {K μ U η : ℝ} {c : Coeff}

theorem normalized_at (h : 1 ≤ K) (hp : Bounded K c) (p : 0 < μ) (d : μ ≤ pick K) :
    1/2 ≤ K * (c.a + c.b * width μ) ∧ c.a + c.b * width μ ≤ 2*K := by
  have k := zero_lt_one.trans_le h
  have w : 0 ≤ width μ := (pow_pos p _).le
  have l : width μ ≤ width (pick K) := pow_le_pow_left₀ p.le d _
  have small : width μ ≤ 1 :=
    l.trans (pow_le_one₀ (pick_small h).1.le (by linarith [(pick_small h).2]))
  have ab := abs_le.mp hp.second
  constructor
  · have aux := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ab.1 w) k.le
    have b := mul_le_mul_of_nonneg_left l (sq_nonneg K)
    linarith only [hp.lower,pick_width h,aux,b]
  have b := (mul_le_mul_of_nonneg_right ab.2 w).trans (mul_le_of_le_one_right k.le small)
  linarith only [hp.upper,b]

theorem free_at (h : 1 ≤ K) (hp : Bounded K c) (p : 0 < μ) (d : μ ≤ pick K) :
    width μ * μ / 3 < c.eval μ ∧ |c.eval μ| ≤ 3*μ^10/μ ∧ tilt (c.eval μ) (depth μ) < π := by
  have hw : 0 < width μ := pow_pos p _
  have k := zero_lt_one.trans_le h
  let C := c.a + c.b * width μ
  have eq : K * μ ≤ 1/256 := (mul_le_mul_of_nonneg_left d k.le).trans_eq (pick_mul h)
  have q := normalized_at h hp p d
  have lo : μ/3 < C := by
    apply lt_of_mul_lt_mul_left _ k.le
    unfold C
    linarith only [eq,q.1]
  have cp : 0 < C := (by positivity : (0:ℝ) < μ/3).trans lo
  have bound : C*μ ≤ 3 := by
    have a : C*μ ≤ 2*K*μ := mul_le_mul_of_nonneg_right q.2 p.le
    linarith only [a,eq]
  change width μ * μ / 3 < width μ * C ∧ |width μ * C| ≤ 3*μ^10/μ ∧ tilt (width μ*C) (depth μ) < π
  refine ⟨by linarith only [mul_lt_mul_of_pos_left lo hw],?_,?_⟩
  · rw [abs_of_pos (mul_pos hw cp),le_div_iff₀ p]
    change width μ*C*μ ≤ 3*width μ
    linarith only [mul_le_mul_of_nonneg_left bound hw.le]
  exact (arctan_lt_pi_div_two _).trans (half_lt_self pi_pos)

theorem thin_at {z ψ : ℝ} (p : 0 < μ) (h : width μ * μ / 3 < z)
    (g : 3*μ^9 < inset ψ 1 1) :
    depth μ ^ 2 < z * inset ψ (depth μ) (depth μ) := by
  have a : 0 < width μ := pow_pos p _
  have b : 0 < width μ * μ / 3 := by positivity
  have w := mul_lt_mul h g.le (by positivity) (b.trans h).le
  rw [inset_scaling]
  have u : depth μ < z * inset ψ 1 1 := by
    unfold depth width at *
    linarith only [w]
  linarith only [mul_lt_mul_of_pos_left u (show 0 < depth μ from sq_pos_of_pos a)]

variable {ι : Type} (R : Blueprint ι)

theorem good_at {d : ℕ} (u : 1 ≤ U) (far : 1/U ≤ η)
    (mar : ∀ i, (R.panel i).polygon.Margin (1/U)) (p : 0 < μ)
    (q : μ ≤ pick (budget U d))
    (gap : ∀ j, 3*μ^9 < inset (R.joint j).start 1 1)
    (dep : ∀ i, (R.path i).length ≤ d) :
    R.Good μ η π := by
  let K := budget U d
  have ge : U ≤ K := budget_ge u d
  have h : 1 ≤ K := u.trans ge
  have inv : 1/K ≤ 1/U := one_div_le_one_div_of_le (zero_lt_one.trans_le u) ge
  have t : 100*μ < 1/U := (mul_le_mul_of_nonneg_left q (by norm_num : (0:ℝ) ≤ 100)).trans_lt
    ((depth_ok h).trans_le inv)
  have small : μ ∈ Ioo (0:ℝ) (1/100) := ⟨p,q.trans_lt (pick_small h).2⟩
  have le : μ ≤ 1/U := by linarith only [t,p]
  have control := controlled R mar
  have valid (i : R.Slot) : R.offsets.level i ≤ d+1 := (dep i.1).trans (Nat.le_succ _)
  have bd (i : R.Slot) : Bounded K (coeff R.offsets (d+1) i) := bounds R.offsets u control _ _
  refine ⟨small,fun i => margin_smaller (A:=R.panel i) (mar i) p le,t.trans_le far,?_,?_⟩
  · intro i
    rw [formula R.offsets (valid i)]
    exact free_at h (bd i) p q
  intro i j
  rw [formula R.offsets (valid i)]
  exact thin_at p (free_at h (bd i) p q).1 (gap j)

#print axioms good_at
end Automatic
end PairedInteger.Strip.Topology
end
