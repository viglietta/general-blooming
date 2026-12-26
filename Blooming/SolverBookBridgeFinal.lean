import SolverBookBridgeEarly
import SolverBookBridgeSweep
import SolverBookReaderPlane

noncomputable section
namespace TriangleTree.Book.BridgeMotion
open SaddleShell Set Real
open scoped Classical
set_option maxHeartbeats 210000
set_option synthInstance.maxSize 512
variable {S t x d u : ℝ}

open Blade.Joint (ContinuousAtPoints Corner)
open Development Development.Reader
open Growth (Patch)
open Deform (Gap Slow)
variable {ι α : Type} [Fintype α] {P : Patch ι α}
    {D : Diagram P} {p q : α → Point} {f g : ι → Face}
    {Q : ι → ℝ → Placement} {A F B δ c M v : ℝ}

variable [Fintype ι]

structure Schedule (P : Patch ι α) (p : α → Point) (Q : ι → ℝ → Placement)
    (S t d : ℝ) extends Sweep P p Q S t d where
  cont : ∀ i, ContinuousAtPoints (Q i)
  zero : ∀ i r, (Q i 0).f r = r
  bond : ∀ i, i ≠ P.root → ∀ w ≤ (2:ℝ), ∀ x, x ∈ P.corners i ∩ P.corners (P.parent i) →
      (Q (P.parent i) w).f (p x) = (Q i w).f (p x)

def landing (b : Rows D q g) :=
  Drive.positions (b.linkage.placed b.linkage.goal b.linkage.finish) D.home q

namespace Schedule
variable (H : Schedule P p Q S t d)
    (a : Rows D p f) (b : Rows D q g) (Z : Budget P p q f A F B δ d)
include H a b Z

theorem endpoint :
    ∃ η, 0 < η ∧ Gap (range P.corners) (landing b) η := by
  obtain ⟨R,e⟩ := (H.toSweep.course a H.cont H.zero H.bond).extract
  have h := Z.tight a b
  have ha := h.nearby e (H.toSweep.final_angle a) Z.angles
  have j : Clears P a.linkage H.toSweep.motion stretch p q D.home A F B δ 4 :=
    .inl ⟨d/6,div_pos H.margin (by norm_num),H.toSweep.clearance D (by norm_num) le_rfl,
      fun i => Z.reaches (D.home i)⟩
  have k := positive e h ha Z.bounded Z.nearby j
  have r : Marked.atTime (R.changed b.linkage stretch ha) D.home q 4 = landing b := by
    exact funext fun i => R.developed b.linkage stretch ha (D.home i) (q i)
  rw [r] at k
  exact k

theorem bloom (T : Budget.Robust P p q A F B δ M c v)
    (e : ∀ u ∈ Ioc (0:ℝ) 1, Nonempty (Early P p (fun i => Q i u) M c u))
    (m : ∀ u ∈ Ioc (1:ℝ) 2, Distinct P D.home p Q u d)
    (r : ContactPolicy) (keep : Bool) :
    ExplicitFile.feasible (Output.data g (Address.terminal b.linkage g)) r keep := by
  have y := H.toSweep.course a H.cont H.zero H.bond
  refine strict_bloom (C:=stretch) (Z.tight a b) y (H.toSweep.final_angle a) Z.angles
    Z.bounded Z.nearby b.marked id continuous_id rfl rfl ?_ r keep
  intro u pos w
  change Clears P a.linkage H.toSweep.motion stretch p q D.home A F B δ u
  rcases le_or_gt u 1 with j|j
  · obtain ⟨e₀⟩ := e u ⟨pos,j⟩
    exact e₀.clears a (fun i => H.toSweep.before i (by linarith)) T ⟨pos,j⟩
  rcases le_or_gt u 2 with l|l
  · refine .inl ⟨d,H.margin,?_,fun x => (Z.reaches (D.home x)).trans ?_⟩
    · rw [Distinct,show (fun i => H.toSweep.motion i u) = fun i => Q i u from
        funext fun i => H.toSweep.before i l]
      exact m u ⟨j,l⟩
    linarith only [H.margin]
  exact .inl ⟨d/6,div_pos H.margin (by norm_num),H.toSweep.clearance D l w,
    fun x => Z.reaches (D.home x)⟩

#print axioms endpoint
#print axioms bloom
end Schedule
end TriangleTree.Book.BridgeMotion
