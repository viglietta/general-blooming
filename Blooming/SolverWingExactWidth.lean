import SolverWingServe
import SolverSampleFits

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve SaddleMount
open Comparisons

namespace Profile

def Short (p : Profile) := -4-1/32 ≤ p.low ∧ p.high ≤ 4+1/32

theorem full_length {p : Profile} (a : p.Terminal) (b : p.Short) :
    p.low = -4-1/32 ∧ p.high = 4+1/32 := by
  have u := (a (-4) (by norm_num)).1.1
  have v := (a 4 (by norm_num)).1.2
  exact ⟨by linarith only [u,b.1],by linarith only [v,b.2]⟩

theorem short {a : Band} (h : bounded a) (z : ℝ) : (uniform a z).Short := by
  simp only [Short,uniform]
  exact ⟨by linarith only [(abs_le.mp h.1).1],by linarith only [h.2]⟩

theorem short_band {a b : Band} (h : bounded a) : (band a b).Short := by
  unfold band
  split
  · exact ⟨le_rfl,le_rfl⟩
  split
  · exact ⟨le_rfl,le_rfl⟩
  exact short h _

theorem short_pair (d : ℝ) (b : Box) (u : bounded (fstBand b)) (v : bounded (sndBand b)) :
    (profiles d b).1.Short ∧ (profiles d b).2.Short := by
  rcases b with _ | ⟨a,b⟩
  · exact ⟨short u d,short v d⟩
  · exact ⟨short_band v,short_band u⟩

theorem station_short {k : ℕ} {I : SingleCut.Instance k} (d : ℝ) (i : A I) (j : B I) :
    (station d i j).1.Short ∧ (station d i j).2.Short := by
  obtain ⟨u,v⟩ := Distributed.rect_bands (padded I) (selector I) (Twelve.marked I) i j
  exact short_pair d _ u v

#print axioms station_short
end Profile
end TriangleTree.Crossing
