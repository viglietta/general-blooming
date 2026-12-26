import SolverBookPlanes
import SolverBookRanks

noncomputable section
namespace TriangleTree.Book.Attach
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress Finset
open scoped Classical
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 512

open SaddleMount SaddleMount.GuardChord
variable {n : ℕ} {r s : ℝ} {i : ℕ}

theorem aim_error (S : Space r n) (a : s*s = 1) (h : i < n) :
    |interceptAt r s i - ((i:ℝ)+1)| ≤ 6*r^16 := by
  let x := (i:ℝ)+1
  have p := S.pos
  have t := tangent_bound S.toSmall (bounds S h)
  have b := Pair.abs_prod t (abs_of_pos (pow_pos p 10)).le
  have c := Pair.abs_prod b (bounds S h)
  rw [show 2*r^19*r^10*(1/r) = 2*r^28 by field_simp] at c
  have d := Pair.abs_prod (show |s| ≤ 1 by nlinarith [sq_abs s,abs_nonneg s])
    (abs_of_pos (by positivity : 0 < 1/r^3)).le
  have e := Pair.abs_prod t d
  rw [show 2*r^19*(1*(1/r^3)) = 2*r^16 by field_simp] at e
  have den := denominator S h
  change 3/4 ≤ 1-2*r^20*x*r^10 at den
  have q : 0 < 1-2*r^20*x*r^10 := by linarith only [den]
  have eq : interceptAt r s i - x =
      (2*r^20*x*(s*(1/r^3)) + 2*r^20*x*r^10*x) / (1-2*r^20*x*r^10) := by
    change (x+2*r^20*x*(s*(1/r^3)))/(1-2*r^20*x*r^10)-x = _
    rw [eq_div_iff q.ne',sub_mul,div_mul_cancel₀ _ q.ne']
    ring
  change |interceptAt r s i - x| ≤ _
  rw [eq,abs_div,abs_of_pos q,div_le_iff₀ q]
  refine (abs_add_le _ _).trans ((add_le_add e c).trans ?_)
  have v := mul_le_mul_of_nonneg_left den (show 0 ≤ 6*r^16 by positivity)
  linarith only [v,S.mono (i:=28) (j:=16) (by decide),pow_pos p 16]

#print axioms aim_error
end TriangleTree.Book.Attach
