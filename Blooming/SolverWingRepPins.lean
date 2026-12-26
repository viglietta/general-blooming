import SolverWingRep
import SolverSampleLayoutPins

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open Blade.Joint (Entry Corner)
open Blade.Joint.Error (Close)
open SaddleShell (Point Placement)
open SaddleKin (coords V Side)
open Book.Attach Balance.Zigzag
open Book.Clear Book.Clear.Order.Layout
open FanSample.Clip (Interval)
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing
open scoped Classical
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
namespace Strip
variable {ι : Type} {a b : ι → Face} {r : ℝ} {n : ℕ}
    {C : Balance.Chain n} {d : Side} {u : ℕ → Point}
    {F : Tile d n → Entry a}
variable {k : ℕ} {I : SingleCut.Instance k} {δ θ : ℝ}
    {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}
    {w : |δ| ≤ 3} {s : Interval} {l : A I → Interval} {t : B I → Interval}

theorem repLEFT (p : PinsL S T w s l u)
    (lo : s.l ≤ r^142) (hi : 1-s.u ≤ r^142)
    (small : ∀ i, (l i).l ≤ r^142 ∧ 1-(l i).u ≤ r^142) :
    ∀ k ≤ Fintype.card (A I), Close (u (rep .left (Fintype.card (A I)) k) -
      corners (leftChain (K:=I) S) .left r k) (r^100) := by
  apply rep_bounds (orderL I)
  · intro i
    rw [p.near]
    exact ((FanSample.Clip.rowLimits S T w i).moved (s:=l i) (small i).1 (small i).2).first
  rw [p.own]
  exact (rim_bounds I S T lo hi).1

theorem repRIGHT (p : PinsR S T w s t u)
    (lo : s.l ≤ r^142) (hi : 1-s.u ≤ r^142)
    (small : ∀ i, (t i).l ≤ r^142 ∧ 1-(t i).u ≤ r^142) :
    ∀ k ≤ Fintype.card (B I), Close (u (rep .right (Fintype.card (B I)) k) -
      corners (rightChain (K:=I) T) .right r k) (r^100) := by
  apply rep_bounds (orderR I)
  · intro i
    rw [p.near]
    exact ((FanSample.Clip.colLimits S T w i).moved (s:=t i) (small i).1 (small i).2).last
  rw [p.own]
  exact (rim_bounds I S T lo hi).2

#print axioms repLEFT
#print axioms repRIGHT
end Strip
end TriangleTree.Crossing
