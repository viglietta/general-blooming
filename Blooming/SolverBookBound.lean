import SolverBookSlope
import SolverBookPlanes

noncomputable section
namespace TriangleTree.Book.Attach
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress Finset
open scoped Classical
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 512

open SaddleMount.GuardChord (slope_bound intercept_bound tangent_bound)
variable {E : Type} [Fintype E] {n i j : ℕ} {r s : ℝ} (G : Incidence E n)
    (S : Space r n) (p : s*s = 1)

theorem positive_line (h : i < n) : 0 < (G.track S p).line i := by
  change 0 < interceptAt r s i
  linarith only [(abs_le.mp (S.aim p h)).1,Nat.cast_nonneg (α:=ℝ) i]

theorem small_line (h : i < n) : |(G.track S p).line i| ≤ 2/r :=
  intercept_bound S.toSmall p (bounds S h) (tangent_bound S.toSmall (bounds S h))

theorem small_rate (h : i < n) :
    |(G.track S p).slope i / reach r| ≤ 2*r^39 := by
  apply slope_bound S.toSmall
  obtain ⟨a,b⟩ := (G.track S p).slope_bounds h
  rw [abs_of_nonneg a]
  exact b.trans ((sub_le_self _ (positive_line G S p (by omega : 0 < n)).le).trans
    (abs_le.mp (small_line G S p h)).2)

theorem chord_rate (a : i < j) (b : j ≤ n) :
    |(G.track S p).chordSlope i j / reach r| ≤ 2*r^39 := by
  apply slope_bound S.toSmall
  obtain ⟨l,u⟩ := (G.track S p).chord_bounds a b
  rw [abs_of_nonneg l]
  exact u.trans ((sub_le_self _ (positive_line G S p (by omega : 0 < n)).le).trans
    (abs_le.mp (small_line G S p (by omega : j-1 < n))).2)

theorem chord_line (a : i < j) (b : j ≤ n) :
    |(G.track S p).intercept i j| ≤ 2/r := by
  obtain ⟨l,u⟩ := (G.track S p).intercept_bounds a b
  rw [abs_of_pos ((positive_line G S p (a.trans_le b)).trans_le l)]
  exact u.trans (abs_le.mp (small_line G S p (by omega : j-1 < n))).2

#print axioms small_rate
#print axioms chord_rate
#print axioms chord_line
end TriangleTree.Book.Attach
