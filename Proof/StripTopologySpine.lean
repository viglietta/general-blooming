import StripTopologyTrack
noncomputable section
namespace PairedInteger.Strip.Topology.Track
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.Strip.Source (explicit_scale)
open DividerSpine (before)
open scoped Classical
set_option maxHeartbeats 320000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

open SaddleMount.EffectivePlane (Plane lift cross det lift_dot)
open SaddleMount.ExplicitNormal (dot dot_scale dot_sub dot_comm)
open SaddleMount.Strip (value)

open SaddleMount.Strip.Source (tangentPlane carryPlanes)
open SaddleMount.Strip (Weld)
open Socket (route carriedSide headAt entryTest)
variable {m : ℕ} (J : SingleCut.Instance m) (j : ℕ) (d : Bool) (i : Fin (groups J))

theorem tangent (A n : Plane) (k : ℕ) (h : dot A.1 A.1 = 1) :
    let v := (tangentPlane A n k).1
    dot v v = 1 ∧ dot v A.1 = 0 := by
  have a := SaddleMount.Strip.axis h
  have t := SaddleMount.EffectivePlane.transmitted a.1 (show A.1 ≠ 0 by intro e; simp [e,dot] at h)
    ((dot_comm _ _).trans a.2.2.2.1)
    (SaddleMount.TrianglePair.Approx.Quant.quantize n.1 (SaddleMount.Strip.Source.normalBits k+4))
  exact ⟨t.1,(dot_comm _ _).trans t.2⟩

theorem before_plane :
    stand J j (before d i) =
    carryPlanes (route (originPlane J j) (series J j d) (accuracy J j) i.val i.isLt.le)
      (originPlane J j) := by
  rcases i with ⟨_|l,h⟩
  · rfl
  rfl

theorem before_band (n : Plane) :
    band J j (before d i) n =
    carriedSide (originPlane J j) (series J j d) (accuracy J j) i.val
      (headAt J (before d i) n) i.isLt.le (tangentPlane (originPlane J j) n (accuracy J j)) := by
  rcases i with ⟨_|l,h⟩
  · change band J j none n = carriedSide _ _ _ 0 (headAt J none n) _ _
    rw [Socket.head_at_root]
    unfold band localBand offsetSide
    rw [Socket.head_at_root]
    rfl
  rfl

theorem after_band {n : Plane} (h : entryTest J n d i = true) :
    band J j (some (d,i)) n =
    carriedSide (originPlane J j) (series J j d) (accuracy J j) (i.val+1)
      (headAt J (before d i) n) i.isLt (tangentPlane (originPlane J j) n (accuracy J j)) := by
  unfold band localBand offsetSide
  rw [Socket.head_before,ite_eq_left h]
  rfl

theorem band_mul {r : ℚ} (h : 0 < r) (t : DividerTree.Support (groups J)) (n : Plane) :
    band J j t (r • n) = band J j t n := by
  unfold band localBand offsetSide
  rw [Socket.head_same J h.ne',Socket.interval_mul h]

theorem weld_band {n : Plane} (h : entryTest J n d i = true)
    (t : det (stand J j (before d i)) (stand J j (some (d,i))) (band J j (before d i) n) ≠ 0) :
    Weld (stand J j (before d i)) (stand J j (some (d,i)))
      (band J j (before d i) n) (band J j (some (d,i)) n) := by
  rw [before_band,before_plane] at t ⊢
  rw [after_band J j d i h]
  have f := series_arm J j d
  exact f.carried_weld i.isLt (tangent _ n _ f.base).2 _ t

#print axioms weld_band
end PairedInteger.Strip.Topology.Track
end
