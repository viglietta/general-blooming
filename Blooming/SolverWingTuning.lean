import SolverWingTolerance

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open Scale

def error (c : ℝ) := min (c/32) (1/512)
def unit (r : ℝ) := 4*r^45
def offset (r c : ℝ) := c*r/4
def price (n m : ℕ) := 2*((n:ℝ)+1)^2+2*((m:ℝ)+1)^2+1
def coefficient (H : ℝ) (n m : ℕ) := 2*(accuracy H+2)+8*price n m

structure Tuning (r H : ℝ) (n m : ℕ) (c : ℝ) : Prop extends SaddleMount.Pair.Small r where
  count : 32 ≤ H
  slack : 0 < c
  cap : c ≤ 1/4
  enough : coefficient H n m * r ≤ error c

variable {H r c : ℝ} {n m : ℕ}

theorem charge (h : 32 ≤ H) : 1 ≤ accuracy H := by
  have t : 0 ≤ H := le_trans (by norm_num) h
  have u : 0 ≤ rest H := by
    unfold rest twice ch vertical lateral normal axial
    positivity
  exact accuracy_pos ((le_trans u (le_add_of_nonneg_right (by norm_num))).trans
    (le_max_right _ _)) u

theorem tune (h : 32 ≤ H) (a : 0 < c) (b : c ≤ 1/4) (s : SaddleMount.Pair.Small r)
    (z : r ≤ error c / coefficient H n m) : Tuning r H n m c := by
  have t : 0 ≤ price n m := by unfold price; positivity
  have k : 0 < coefficient H n m := by unfold coefficient; linarith only [charge h,t]
  exact ⟨s,h,a,b,by rw [mul_comm]; exact (le_div_iff₀ k).mp z⟩

namespace Tuning
variable (t : Tuning r H n m c)
include t

theorem budget : 2*(accuracy H+2)*r ≤ error c ∧ 8*price n m*r ≤ error c := by
  have a : 0 ≤ price n m := by unfold price; positivity
  have b := t.enough
  unfold coefficient at b
  constructor <;> linarith only [b,mul_nonneg a t.pos.le,
    mul_le_mul_of_nonneg_right (charge t.count) t.pos.le,t.pos]

theorem thin : 2*unit r ≤ r^44 := by
  unfold unit
  linarith only [t.drop 45 44,pow_pos t.pos 45]

theorem guard : Tolerance r H (unit r) (error c) := by
  have a : error c ≤ 1/512 := min_le_right _ _
  exact ⟨t.toSmall,by unfold unit; linarith only [pow_pos t.pos 45],
    by linarith only [t.thin,pow_pos t.pos 44],t.budget.1,
    by linarith only [a],charge t.count⟩

theorem standard : Tolerance r H (r^44) (error c) :=
  ⟨t.toSmall,t.guard.lower.trans t.guard.upper,le_rfl,t.budget.1,t.guard.size,charge t.count⟩

theorem ratio : r^44*offset r c/unit r = c/16 := by
  have p := t.pos
  unfold unit offset
  field_simp
  ring

theorem modest : |offset r c| ≤ 3 := by
  unfold offset
  have h := mul_le_mul_of_nonneg_right t.cap t.pos.le
  rw [abs_of_pos (div_pos (mul_pos t.slack t.pos) (by norm_num))]
  linarith only [h,t.tiny]

theorem weak {u : ℝ} (h : |u| ≤ price n m) :
    |unit r*u| ≤ r^44*error c/2 := by
  rw [abs_mul,abs_of_pos t.guard.zoom]
  apply (mul_le_mul_of_nonneg_left h t.guard.zoom.le).trans
  unfold unit
  linarith only [mul_le_mul_of_nonneg_left t.budget.2 (pow_pos t.pos 44).le]

theorem small {u : ℝ} (h : |u| ≤ price n m) : |unit r*u| ≤ r^44 :=
  (t.weak h).trans (by linarith only [
    mul_le_mul_of_nonneg_left t.guard.size (pow_pos t.pos 44).le,pow_pos t.pos 44])

theorem slack_scale : 4*r ≤ c := by
  have g : error c ≤ c/32 := min_le_left _ _
  linarith only [g,t.budget.1,mul_le_mul_of_nonneg_right (charge t.count) t.pos.le,t.pos]

#print axioms standard
#print axioms weak
end Tuning
end TriangleTree.Crossing
