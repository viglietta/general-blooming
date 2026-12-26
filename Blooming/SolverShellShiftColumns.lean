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

theorem right_rails {r D : ℝ} {T : Scale I r D} {m : ℕ} {P Q : Point}
    {i j : Col I} {u v : ℝ} (h : Z.colNum j < Z.colNum i)
    (f : Gauge m .right ((Z.board T).col i) (Front.blade Z T (.inr i)) u P)
    (g : Gauge m .right ((Z.board T).col j) (Front.blade Z T (.inr j)) v Q)
    (a : Window.Admits .right ((Z.board T).col i) u .whole)
    (b : Window.Admits .right ((Z.board T).col j) v .whole)
    (ord : 2*|v| ≤ r^10 ∨ u = Front.finish Z T (.inr i)) :
    Reserved m P Q := by
  simp only [Front.finish,Sum.elim_inr] at ord
  exact reserve (col_index Z h) (Front.mountedR Z T i) (Front.mountedR Z T j)
    (Front.pitch_both T).2 (Front.soundR Z T i) (Front.soundR Z T j)
    (panel_col Z T i) (panel_col Z T j) f g a b ord

theorem right_gap (s : Sampled (Z.board S)) (stage : Front.Stage Z S dial)
    {i j : Col I} (h : Z.colNum j < Z.colNum i)
    (hx : x ∈ Front.blade Z S (.inr i)) (hy : y ∈ Front.blade Z S (.inr j)) :
    Reserved (capacity (bound I)) (bladePoint Z S dial (.inr i) x) (bladePoint Z S dial (.inr j) y) :=
  right_rails (T:=S) (i:=i) (j:=j) h (col_gauge s dial i hx) (col_gauge s dial j hy)
    (right_whole stage i) (right_whole stage j) (right_order stage h)

#print axioms right_gap
end FreeNet.Distributed.Twelve.ShellScale.Local
