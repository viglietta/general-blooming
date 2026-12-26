import SolverShellShiftRows
import SolverShellShiftColumns
import SolverShellShiftDistance
import SolverShellShiftLast

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Local
open Rational SaddleKin
open SaddleShell (Point sqDist)
open scoped Classical
set_option maxHeartbeats 100000
set_option synthInstance.maxSize 512

variable {n : ℕ}
variable {I : SingleCut.Instance n} {Z : Scheme I}
    {S : Scale I (front (bound I)) (lever (bound I))}
    {dial : Blade I → ℝ} {x y : SaddlePolygon.Point}

theorem cross_gap (s : Sampled (Z.board S)) (stage : Front.Stage Z S dial)
    {i : Row I} {j : Col I}
    (hx : x ∈ Front.blade Z S (.inl i)) (hy : y ∈ Front.blade Z S (.inr j)) :
    Apart (bound I) (bladePoint Z S dial (.inl i) x) (bladePoint Z S dial (.inr j) y) := by
  rcases other_gap stage hx hy with a|⟨rel,e⟩
  · exact far_gap a
  exact from_reserve (last_gap (i:=i) (j:=j) rel e (row_gauge s dial i hx) (col_gauge s dial j hy))

theorem blades_gap (s : Sampled (Z.board S)) (stage : Front.Stage Z S dial)
    {i j : Blade I} (ne : i ≠ j) (hx : x ∈ Front.blade Z S i) (hy : y ∈ Front.blade Z S j) :
    Apart (bound I) (bladePoint Z S dial i x) (bladePoint Z S dial j y) := by
  rcases i with i|i <;> rcases j with j|j
  · rcases lt_or_gt_of_ne (Z.row_inj.ne (show i ≠ j by simpa using ne)) with h|h
    · exact (from_reserve (left_gap s stage (place_lt h) hy hx)).symm
    exact from_reserve (left_gap s stage (place_lt h) hx hy)
  · exact cross_gap s stage hx hy
  · exact (cross_gap s stage hy hx).symm
  rcases lt_or_gt_of_ne (Z.col_inj.ne (show i ≠ j by simpa using ne)) with h|h
  · exact (from_reserve (right_gap s stage (place_lt h) hy hx)).symm
  exact from_reserve (right_gap s stage (place_lt h) hx hy)

#print axioms cross_gap
#print axioms blades_gap
end FreeNet.Distributed.Twelve.ShellScale.Local
