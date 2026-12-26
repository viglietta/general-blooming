import SolverShellShiftOpposite
import SolverShellShiftNominal

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Local
open Rational SaddleKin
open DividerTree (Support)
open scoped Classical
set_option maxHeartbeats 140000
set_option synthInstance.maxSize 512

theorem chart_gap {b : ℕ} {U T : Set SaddleShell.Point} {P Q : SaddleShell.Point}
    (p : Chart (capacity b) U P) (q : Chart (capacity b) T Q)
    (e : ∀ X ∈ U, ∀ Y ∈ T, X ≠ Y) : Apart b P Q :=
  shrink (gap p q e)

variable {n : ℕ} {I : SingleCut.Instance n} {Z : Scheme I}
    {S : Scale I (front (bound I)) (lever (bound I))}
    {dial : Blade I → ℝ} {x y : SaddlePolygon.Point} {i j : Support (groups I)}

theorem supports_gap (s : Sampled (Z.board S)) (stage : Front.Stage Z S dial)
    (ne : Sum.inl i ≠ (Sum.inl j : Tile I))
    (u : ¬ Z.link (.inl i) (.inl j)) (v : ¬ Z.link (.inl j) (.inl i))
    (hx : x ∈ Z.support S i) (hy : y ∈ Z.support S j) :
    Apart (bound I) (Z.spatial S 0 (.inl i) x) (Z.spatial S 0 (.inl j) y) := by
  apply chart_gap (support_chart (p:=i) s hx) (support_chart (p:=j) s hy)
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ e
  have d := (support_fixed (Z:=Z) (S:=S) dial i a).trans
    (e.trans (support_fixed (Z:=Z) (S:=S) dial j b).symm)
  exact (Z.connected S stage ne (x:=a) (y:=b) ha hb d).elim u v

theorem mixed_gap (s : Sampled (Z.board S)) (stage : Front.Stage Z S dial)
    {j : Blade I} (u : ¬ Z.link (.inl i) (.inr j))
    (hx : x ∈ Z.support S i) (hy : y ∈ Front.blade Z S j) :
    Apart (bound I) (Z.spatial S 0 (.inl i) x) (bladePoint Z S dial j y) := by
  rcases j with l|k
  · apply chart_gap (support_chart (p:=i) s hx) (row_gauge s dial l hy .whole (left_whole stage l))
    rintro _ ⟨a,ha,rfl⟩ _ ⟨q,hq,b,hb,rfl⟩ e
    simp only [Scheme.spatial,Sum.elim_inl] at e
    have h := Window.allows (Front.soundL Z S l) hq
    exact u (Z.row_contact S l (p:=i) (z:=a) (x:=b) ha hb h (congrArg point e.symm)).1
  · apply chart_gap (support_chart (p:=i) s hx) (col_gauge s dial k hy .whole (right_whole stage k))
    rintro _ ⟨a,ha,rfl⟩ _ ⟨q,hq,b,hb,rfl⟩ e
    simp only [Scheme.spatial,Sum.elim_inl] at e
    have h := Window.allows (Front.soundR Z S k) hq
    exact u (Z.col_contact S k (p:=i) (z:=a) (x:=b) ha hb h (congrArg point e.symm)).1

theorem stage_gap (s : Sampled (Z.board S)) (stage : Front.Stage Z S dial)
    {i j : Tile I} (ne : i ≠ j) (u : ¬ Z.link i j) (v : ¬ Z.link j i)
    (hx : x ∈ Z.zone S i) (hy : y ∈ Z.zone S j) :
    Apart (bound I) (Z.spatial S dial i x) (Z.spatial S dial j y) := by
  rcases i with i|i <;> rcases j with j|j
  · rw [support_fixed dial i x,support_fixed dial j y]
    exact supports_gap s stage ne u v hx hy
  · rw [support_fixed dial i x]
    exact mixed_gap s stage u hx hy
  · rw [support_fixed dial j y]
    exact (mixed_gap s stage v hy hx).symm
  exact blades_gap s stage (show i ≠ j by simpa using ne) hx hy

theorem clearance (s : Sampled (Z.board S)) (R : Z.Route S (Scheme.bent I)) :
    ApartAt R (separation (bound I)) := by
  intro q hq i j ne u v x hx y hy
  have a := stage_gap s (R.stage q hq) ne u v hx hy
  unfold Apart at a
  exact a

#print axioms stage_gap
#print axioms clearance
end FreeNet.Distributed.Twelve.ShellScale.Local
