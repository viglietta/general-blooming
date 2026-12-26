import SolverShellShiftTrailData
import SolverShellShiftWingRun

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.ChainData
open Complexity DividerSpine
set_option maxHeartbeats 300000
variable {Ω : Type} {s : Ω → Word} {C : Ω → Chain} {a b : Ω → ℕ} {u : Ω → ℝ}

theorem bridgeTipData (s : Ω → Word) (d : Bool) : PointData s (fun _ => Chain.bridgeTip d) := by
  have x := (Scalar.numeral s 9).div (Scalar.numeral s 10)
  have y := (Scalar.numeral s 8).div (Scalar.numeral s 10)
  cases d
  · exact ⟨x,y⟩
  exact ⟨y,x⟩

variable (h : ChainData s C)
include h

theorem railPt (d : Bool) (t : Count s a) (k : Scalar s u) :
    PointData s (fun x => (C x).anchor d (a x) (u x)) := by
  have y := ((h.entry a t).sub ((h.gradient a t).mul k)).neg.div h.reach
  cases d
  · exact ⟨k,y⟩
  exact ⟨y,k⟩

theorem cutHeight (t : Count s a) (k : Scalar s u) :
    Scalar s (fun x => (C x).cut (a x) (u x)) := by
  have v := Count.add t (Count.const s 1)
  have e := (h.entry _ v).add ((Scalar.one s).div (Scalar.numeral s 2))
  exact e.sub (((h.gradient _ v).add (h.adjustment t)).mul k)

theorem cutPt (d : Bool) (t : Count s a) (k : Scalar s u) :
    PointData s (fun x => (C x).cutAt d (a x) (u x)) := by
  have y := (h.cutHeight t k).neg.div h.reach
  cases d
  · exact ⟨k,y⟩
  exact ⟨y,k⟩

theorem exitAt (t : Count s a) : Scalar s (fun x => (C x).exit (a x)) := by
  have z := h.high h.len
  have m := (h.rise.add (h.gradient _ (Count.add t (Count.const s 1)))).add (h.adjustment t)
  exact z.sub ((h.finish.sub (h.cutHeight t z)).div m)

theorem cutEntry (d : Bool) (t : Count s a) :
    PointData s (fun x => (C x).entry d (a x)) := h.cutPt d t (Scalar.midpoint t)

theorem cutExit (d : Bool) (t : Count s a) :
    PointData s (fun x => (C x).outlet d (a x)) := h.cutPt d t (h.exitAt t)

theorem rails (d : Bool) (t : Count s a) (w : Count s b) :
    TrailData s (fun x => (C x).rails d (a x) (b x)) := by
  refine ⟨Count.add (Count.mul (Count.const s 2) (Count.sub w t)) (Count.const s 1),?_⟩
  intro _ j
  have i := Count.add t (Count.half j)
  have lo := (Scalar.station i).sub (h.width.div (Scalar.numeral s 2))
  exact PointData.branch (Flag.eq (Count.parity j) (Count.const s 0))
    (h.railPt d i lo) (h.railPt d i (h.high i))

theorem runTo (d : Bool) (t : Count s a) (w : Count s b) :
    TrailData s (fun x => (C x).runTo d (a x) (b x)) := by
  have L := h.rails d t w
  have R := TrailData.pair (h.cutEntry d w) (h.cutExit d w)
  exact TrailData.branch (Flag.lt w h.len) (L.join R) L

#print axioms runTo
end FreeNet.Distributed.Twelve.ShellScale.Code.ChainData
