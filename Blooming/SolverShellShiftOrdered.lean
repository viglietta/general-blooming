import SolverShellShiftParallel

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Local
open Rational
open SaddleShell (sqDist)
open scoped Classical
set_option maxHeartbeats 120000
set_option synthInstance.maxSize 512
variable {n : ℕ} {I : SingleCut.Instance n} {Z : Scheme I}
    {S : Scale I (front (bound I)) (lever (bound I))}
    {dial : Blade I → ℝ}

theorem index_order {i j : ℕ} (hi : 1 ≤ j) (h : j < i) : j-1 < i-1 := by omega

theorem left_order (stage : Front.Stage Z S dial)
    {i j : Row I} (h : Z.rowNum j < Z.rowNum i)
    : 2*|dial (.inl j)| ≤ (front (bound I))^10 ∨ dial (.inl i) = Front.finish Z S (.inl i) := by
  rcases stage with ⟨p,e,rfl⟩|rel
  · exact .inl (Front.small_dial S.left.toSmall e _)
  rcases rel.left i j h with eq|eq
  · exact .inl (by rw [eq]; exact Front.small_five S.left.toSmall)
  exact .inr eq

theorem right_order (stage : Front.Stage Z S dial)
    {i j : Col I} (h : Z.colNum j < Z.colNum i)
    : 2*|dial (.inr j)| ≤ (front (bound I))^10 ∨ dial (.inr i) = Front.finish Z S (.inr i) := by
  rcases stage with ⟨p,e,rfl⟩|rel
  · exact .inl (Front.small_dial S.left.toSmall e _)
  rcases rel.right i j h with eq|eq
  · exact .inl (by rw [eq]; exact Front.small_five S.left.toSmall)
  exact .inr eq

#print axioms left_order
#print axioms right_order
end FreeNet.Distributed.Twelve.ShellScale.Local
