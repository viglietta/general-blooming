import SolverShellShiftRails

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Local
open Rational
open SaddleShell (Point)
open scoped Classical
set_option maxHeartbeats 80000
set_option synthInstance.maxSize 512
variable {n : ℕ} {I : SingleCut.Instance n} {Z : Scheme I}
    {S : Scale I (front (bound I)) (lever (bound I))}
    {dial : Blade I → ℝ} {x y : SaddlePolygon.Point}

theorem left_rails {r D : ℝ} {T : Scale I r D} {m : ℕ} {P Q : Point}
    {i j : Row I} {u v : ℝ} (h : Z.rowNum j < Z.rowNum i)
    (f : Gauge m .left ((Z.board T).row i) (Front.blade Z T (.inl i)) u P)
    (g : Gauge m .left ((Z.board T).row j) (Front.blade Z T (.inl j)) v Q)
    (a : Window.Admits .left ((Z.board T).row i) u .whole)
    (b : Window.Admits .left ((Z.board T).row j) v .whole)
    (ord : 2*|v| ≤ r^10 ∨ u = Front.finish Z T (.inl i)) :
    Reserved m P Q := by
  simp only [Front.finish,Sum.elim_inl] at ord
  exact reserve (row_index Z h) (Front.mountedL Z T i) (Front.mountedL Z T j)
    (Front.pitch_both T).1 (Front.soundL Z T i) (Front.soundL Z T j)
    (panel_row Z T i) (panel_row Z T j) f g a b ord

theorem left_gap (s : Sampled (Z.board S)) (stage : Front.Stage Z S dial)
    {i j : Row I} (h : Z.rowNum j < Z.rowNum i)
    (hx : x ∈ Front.blade Z S (.inl i)) (hy : y ∈ Front.blade Z S (.inl j)) :
    Reserved (capacity (bound I)) (bladePoint Z S dial (.inl i) x) (bladePoint Z S dial (.inl j) y) :=
  left_rails (T:=S) (i:=i) (j:=j) h (row_gauge s dial i hx) (row_gauge s dial j hy)
    (left_whole stage i) (left_whole stage j) (left_order stage h)

#print axioms left_gap
end FreeNet.Distributed.Twelve.ShellScale.Local
