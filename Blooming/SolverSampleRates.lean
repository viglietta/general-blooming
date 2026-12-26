import SolverSampleBend

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open SaddleMount
namespace Strip
variable {m : ℕ} (L : Strip m) (d : Side) {r : ℝ} (i : ℕ) (a : ℝ)
    (s : Pair.Small r) (ok : ∀ j, Fits (L.profile j)) {x y : Index m}
include s ok

theorem rising (l : x < y) :
    r^20 ≤ secant d (L.node d r i a x) (L.node d r i a y) := by
  have c (j : ℕ) : 1 ≤ center j := by
    unfold center
    linarith only [Nat.cast_nonneg (α:=ℝ) j]
  have u := (abs_le.mp (L.estimate d i a s ok l)).1
  have v := mul_le_mul_of_nonneg_left
    (add_le_add (c (L.station (cell x))) (c (L.station (cell y)))) (pow_nonneg s.pos.le 20)
  unfold middle at u
  linarith only [u,v,pow_pos s.pos 20]

theorem shallow (w : ∀ j, |center (L.station j)| ≤ 1/r) (l : x < y) :
    secant d (L.node d r i a x) (L.node d r i a y) ≤ 3*r^19 := by
  have u := (abs_le.mp (L.estimate d i a s ok l)).2
  have b (j) := (abs_le.mp (GuardChord.tangent_bound s (w j))).2
  unfold middle at u
  linarith only [u,b (cell x),b (cell y),s.mono (by decide : 19 ≤ 20),pow_pos s.pos 20]

theorem height_strict : StrictMono (fun x => d.base (L.node d r i a x).z) := by
  intro x y h
  have u := sub_pos.mpr (L.along_strict d i a s ok h)
  have v := (pow_pos s.pos 20).trans_le (L.rising d i a s ok h)
  exact sub_pos.mp (by simpa only [zero_mul] using (lt_div_iff₀ u).mp v)

#print axioms shallow
#print axioms height_strict
end Strip

end TriangleTree.FanSample
