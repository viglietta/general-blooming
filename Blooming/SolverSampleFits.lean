import SolverSamplePoint
import DistributedGrid

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve SaddleMount
open Comparisons

structure Fits (p : Profile) : Prop where
  low : -5 ≤ p.low
  high : p.high ≤ 5
  wide : 1/16 ≤ p.high - p.low
  base : |p.base| ≤ 3
  slope : |p.slope| ≤ 1/4

namespace Fits
variable {p : Profile}

theorem endpoint (f : Fits p) (b : Bool) : |atEnd p b| ≤ 5 := by
  rw [abs_le]
  cases b <;> simp only [atEnd,ite_true,ite_false,Bool.false_eq_true] <;>
    constructor <;> linarith only [f.low,f.high,f.wide]

theorem value (f : Fits p) {t : ℝ} (h : |t| ≤ 5) : |p.height t| ≤ 5 := by
  have b := mul_le_mul f.slope h (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at b
  exact (abs_add_le _ _).trans (by linarith only [b,f.base])

theorem uniform {a : Band} {z : ℝ} (h : bounded a) (u : |z| ≤ 3) :
    Fits (Profile.uniform a z) :=
  ⟨by simp only [Profile.uniform]; linarith only [(abs_le.mp h.1).1],
    by simp only [Profile.uniform]; linarith only [h.2],
    by simp only [Profile.uniform]; linarith only [a.ordered],u,by norm_num [Profile.uniform]⟩

theorem tilt (b : Bool) : Fits (Profile.tilt b) := by
  cases b <;> constructor <;> norm_num [Profile.tilt]

theorem band {a b : Band} (h : bounded a) : Fits (Profile.band a b) := by
  unfold Profile.band
  split
  · exact tilt _
  split
  · exact tilt _
  exact uniform h (by norm_num)

theorem both (b : Box) {d : ℝ} (h : |d| ≤ 3) (u : bounded (fstBand b))
    (v : bounded (sndBand b)) :
    Fits (Profile.profiles d b).1 ∧ Fits (Profile.profiles d b).2 := by
  rcases b with _ | ⟨a,b⟩
  · exact ⟨uniform u h,uniform v h⟩
  · exact ⟨band v,band u⟩

theorem station {n : ℕ} {I : SingleCut.Instance n} (i : A I) (j : B I)
    {d : ℝ} (h : |d| ≤ 3) :
    Fits (Profile.station d i j).1 ∧ Fits (Profile.station d i j).2 := by
  obtain ⟨u,v⟩ := Distributed.rect_bands (padded I) (selector I) (Twelve.marked I) i j
  exact both _ h u v

#print axioms station
end Fits

end TriangleTree.FanSample
