import SolverBookPose
import SolverBookSpin

noncomputable section
namespace TriangleTree.Book.Attach
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress Finset
open scoped Classical
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 512

open SaddleKin (V coords point)
open Comparisons Comparisons.Wing Balance.Zigzag

variable {k : ℕ} (I : SingleCut.Instance k) {r σ : ℝ}
    (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))
    {α c : Cut (Fintype.card (A I)) → ℝ}
    {β d : Cut (Fintype.card (B I)) → ℝ} {p q : V}
    (x : A I) (y : B I)
    {z g : ℝ}

structure Shift (r σ : ℝ) (p q : V) (u : ℝ) : Prop where
  x : |q.x-p.x| ≤ 2*r^39
  y : |q.y-p.y| ≤ 2*r^39
  linear : |q.z-p.z-σ*u| ≤ 2*σ*r^12

theorem Change.shift {u : ℝ} (h : Change r σ p q u) (a : 0 ≤ σ) (b : 0 < r) :
    Shift r σ p q u := by
  constructor
  · linarith only [h.x,pow_pos b 39]
  · linarith only [h.y,pow_pos b 39]
  linarith only [h.linear,mul_nonneg a (pow_pos b 12).le]

theorem Change.lower {u : ℝ} {v : V} (h : Change r σ p q u)
    (e : Descent r σ z q v) (b : SaddleMount.Pair.Small r)
    (t : 0 ≤ σ) (m : 2*σ ≤ r^44) : Shift r σ p v (u-z) := by
  refine ⟨(abs_sub_le _ q.x _).trans ?_,(abs_sub_le _ q.y _).trans ?_,?_⟩
  · linarith only [h.x,e.x,b.drop 44 39,t,m]
  · linarith only [h.y,e.y,b.drop 44 39,t,m]
  have a := mul_le_mul_of_nonneg_left (b.mono (i:=37) (j:=12) (by decide)) t
  rw [abs_le]
  constructor <;> linarith only [a,abs_le.mp h.linear,abs_le.mp e.linear]

theorem displacementL (a : 0 ≤ σ) (b : 2*σ ≤ r^44) (w : Angles σ α c)
    (s : Opening (footL I S) (footR I T) σ z g) (u : Initial r (abscissa I x) (ordinate I y) p) :
    Shift r σ p (point ((placeL I S T w s x).f (coords p))) (heightL I S α x-z) := by
  have h := movementL I S T x y a b w u
  have v := h.bounded u (in_range I S T x y a b).toBox
  have m : σ ≤ 1 := by linarith only [b,S.drop 44 0]
  exact h.lower (s.descent (binding I S T) a m v) S.toSmall a b

include S in
theorem displacementR (a : 0 ≤ σ) (b : 2*σ ≤ r^44) (w : Angles σ β d)
    (u : Initial r (abscissa I x) (ordinate I y) q) :
    Shift r σ q (point ((placeR I T w y).f (coords q))) (-heightR I T β y) :=
  (movementR I S T x y a b w u).shift a S.pos

#print axioms displacementL
#print axioms displacementR
end TriangleTree.Book.Attach
