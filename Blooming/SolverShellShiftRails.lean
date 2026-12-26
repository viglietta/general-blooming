import SolverShellShiftGauge

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Local
open SaddleKin
open SaddleShell (Point)
open scoped Classical
set_option maxHeartbeats 85000
set_option synthInstance.maxSize 512

variable {m n : ℕ} {r D : ℝ} {I : SingleCut.Instance n} {Z : Scheme I} {S : Scale I r D}
    {dial : Blade I → ℝ} {P Q : Point}

theorem panel_row (Z : Scheme I) (S : Scale I r D) (i : Row I) :
    Front.blade Z S (.inl i) ⊆ Front.Panel ((Z.board S).row i) := by
  unfold Front.blade
  exact Front.panelL Z S i

theorem panel_col (Z : Scheme I) (S : Scale I r D) (i : Col I) :
    Front.blade Z S (.inr i) ⊆ Front.Panel ((Z.board S).col i) := by
  unfold Front.blade
  exact Front.panelR Z S i

theorem row_index (Z : Scheme I) {i j : Row I} (h : Z.rowNum j < Z.rowNum i) :
    Z.rowNum j-1 < Z.rowNum i-1 :=
  index_order (place_pos Z.rowKey j) h

theorem col_index (Z : Scheme I) {i j : Col I} (h : Z.colNum j < Z.colNum i) :
    Z.colNum j-1 < Z.colNum i-1 :=
  index_order (place_pos Z.colKey j) h

#print axioms row_index
#print axioms col_index
end FreeNet.Distributed.Twelve.ShellScale.Local
