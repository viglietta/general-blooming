import SolverBookTrack
import SolverBookLift

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open Book.Attach Balance
open Finset
variable {n : ℕ} {E : Type} [Fintype E] {r : ℝ}

theorem minimum_mass (G : Incidence E n) (u : ∀ e, r ≤ G.p e)
    {i : ℕ} (h : i < n) : r ≤ mass G.p G.rank i := by
  obtain ⟨e,k⟩ := G.cover i h
  unfold mass
  refine le_trans ?_ (single_le_sum (f:=fun j => if G.rank j = i then G.p j else 0)
    (fun j _ => ?_) (mem_univ e))
  · rw [ite_eq_left k]
    exact u e
  split
  · exact (G.pos j).le
  exact le_rfl

theorem speed_bound (C : Chain n) {i : ℕ} (h : i ≤ n) : C.speed i ≤ 1 := by
  by_cases z : i = 0
  · simp [z,Chain.speed]
  have t := C.decreasing (i:=0) (by omega) h
  simpa [Chain.speed] using t.le

theorem next_step (C : Chain n) {i : ℕ} (h : i < n) :
    C.w i / 1001 ≤ C.time (i+1) - C.time i := by
  have e : C.w i / 1001 = C.speed i - C.speed (i+1) := by rw [C.fast]; ring
  have p := C.pos h.le
  have q := C.pos (i:=i+1) h
  have b := (mul_le_of_le_one_left q.le (speed_bound C h.le)).trans (speed_bound C (i:=i+1) h)
  have g : C.time (i+1) - C.time i = (C.speed i - C.speed (i+1))/(C.speed (i+1)*C.speed i) := by
    unfold Chain.time
    field_simp
  rw [e,g,le_div_iff₀ (mul_pos q p)]
  exact mul_le_of_le_one_right (sub_nonneg.mpr (C.decreasing (Nat.lt_succ_self i) h).le)
    ((mul_comm _ _).trans_le b)

theorem separation (C : Chain n) (h : ∀ i < n, r ≤ C.w i) (s : SaddleMount.Pair.Small r)
    {i j : ℕ} (l : i < j) (u : j ≤ n) :
    1 ≤ travel r (C.time i) - travel r (C.time j) := by
  have a : C.time (i+1) ≤ C.time j := by
    rcases (show i+1 ≤ j from l).eq_or_lt with e|lt
    · rw [e]
    exact (C.increasing lt u).le
  have b : r^40 ≤ C.time j - C.time i := by
    linarith only [a,s.drop 40 1,h i (l.trans_le u),next_step C (l.trans_le u),s.pos]
  unfold travel Book.Attach.reach
  rw [show -(1/r^40)*C.time i - -(1/r^40)*C.time j = (C.time j-C.time i)/r^40 by ring,
    le_div_iff₀ (pow_pos s.pos _),one_mul]
  exact b

#print axioms minimum_mass
#print axioms separation
end TriangleTree.Crossing
