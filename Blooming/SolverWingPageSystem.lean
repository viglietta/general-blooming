import SolverWingPin

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Pattern Comparisons.Wing
open Book.Attach Balance.Zigzag
open SaddleShell (Placement)
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {k : ℕ} {I : SingleCut.Instance k} {r H : ℝ}
  {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}

open FanSample (rowTurns colTurns rowChart colChart bound rowSlot colSlot)
open SaddleKin (leftD rightD leftH rightH intercept)
open SaddleMount.DividerPose (Pivot Site)
open SaddleKin (V sq)
variable {U : Type} [TopologicalSpace U]

open SaddleKin (coords)
open Blade.Joint (ContinuousAtPoints)

variable {n : ℕ} {C : Balance.Chain n} {d : SaddleKin.Side}
  {X : Type} [DecidableEq X] {e : X ≃ Fin n} {s : U}

structure PageSystem (C : Balance.Chain n) (d : SaddleKin.Side) (r : ℝ)
    (e : X ≃ Fin n) (axis origin : X → V)
    (A : U → Placement) (s : U) (input : X → ℝ) where
  parent : Cut n → U → Placement
  child : Cut n → U → Placement
  edge : X → U → Placement
  blade : X → U → Placement
  joint : ∀ j, Pin (parent j) (child j) (supportAxis C d r j).d (supportAxis C d r j).o s (0,0)
  path : ∀ i, Route parent child A (incoming e i) (edge i)
  mount : ∀ i, Pin (edge i) (blade i) (axis i) (origin i) s
    (Spin.dial (axis i) (r^27/2) (input i))

namespace PageSystem

variable {axis origin : X → V} {A : U → Placement} {input : X → ℝ}
    (B : PageSystem C d r e axis origin A s input)

structure Measured (B : PageSystem C d r e axis origin A s input) where
  support : Hand U C d r
  turn : ∀ i, Spun U (axis i)
  flat : ∀ j, (support.arm j).spin s = (0,0)
  start : ∀ i, (turn i).spin s = Spin.dial (axis i) (r^27/2) (input i)
  acts : ∀ i x p, (B.blade i x).f (coords p) =
    (A x).f (coords (support.action x (incoming e i) ((turn i).angle (origin i) x p)))

theorem measure [PreconnectedSpace U] (h : ∀ i, 0 < sq (axis i)) : Nonempty B.Measured := by
  obtain ⟨a,g,k⟩ := Hand.recover B.joint
  have f (i) := (B.mount i).measure (h i) (Spin.valid_dial _ _ _)
  choose m init z using f
  refine ⟨⟨a,m,g,init,?_⟩⟩
  intro i x p
  exact (z i x p).trans ((B.path i).propagate k x _)

namespace Measured
variable {B} (a : B.Measured)

theorem root (pr : SaddleMount.Pair.Small r) (i : X)
    (length : sq (axis i) ≤ 3) (h : |input i| ≤ 4) :
    0 ≤ (a.turn i).side s ∧ (a.turn i).signal r s = input i := by
  have p := half_pos (pow_pos pr.pos 27)
  have z := Spin.small_dial p (by linarith only [pr.drop 27 0]) length
    (h.trans (by norm_num : (4:ℝ) ≤ 5))
  rw [Spun.side,Spun.signal,a.start]
  exact ⟨sub_nonneg.mpr z.1.le,z.2⟩

theorem stationary (j : Cut n) :
    0 ≤ a.support.facing s j ∧ a.support.input s j = 0 := by
  simp [Hand.facing,Hand.input,Spun.side,Spun.response,a.flat]

#print axioms root
end Measured
#print axioms measure
end PageSystem
end TriangleTree.Crossing
