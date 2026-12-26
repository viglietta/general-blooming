import SolverSampleShellFrame
import SolverSampleShellMark
import SolverFanBallCase

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample Layout Spread
set_option maxHeartbeats 340000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {k : ℕ} {I : SingleCut.Instance k} {μ : ℝ}

structure Template (I : SingleCut.Instance k) where
  L : Mounted (2*Fintype.card (A I)+3)
  R : Mounted (2*Fintype.card (B I)+3)
  row : ∀ i : A I, Mounted (rowTurns i+2)
  col : ∀ j : B I, Mounted (colTurns j+2)
  φ : ℝ
  ψ : A I → ℝ
  χ : B I → ℝ
  seam : R.Register L ((support .right (orderR I)).atSide none)
    ((support .left (orderL I)).atSide none) false true φ
  rows : ∀ i, L.Register (row i) ((support .left (orderL I)).atSide (some i)) 0 true false (ψ i)
  cols : ∀ j, R.Register (col j) ((support .right (orderR I)).atSide (some j)) 0 false true (χ j)

namespace Template
open Filter Set Topology
variable (M : Template I)

structure Fits (μ : ℝ) : Prop where
  L : M.L.shape.Fits μ
  R : M.R.shape.Fits μ
  row : ∀ i, (M.row i).shape.Fits μ
  col : ∀ j, (M.col j).shape.Fits μ
  seam : Aperture μ M.φ
  rows : ∀ i, Aperture μ (M.ψ i)
  cols : ∀ j, Aperture μ (M.χ j)

theorem fits : ∀ᶠ μ : ℝ in 𝓝 0, 0 < μ → M.Fits μ := by
  have x := eventually_all.mpr (fun i => (M.row i).shape.fits)
  have y := eventually_all.mpr (fun j => (M.col j).shape.fits)
  have d : ∀ᶠ μ : ℝ in 𝓝 0, μ < Real.sin M.φ := gt_mem_nhds M.seam.sine
  have r : ∀ᶠ μ : ℝ in 𝓝 0, ∀ i, μ < Real.sin (M.ψ i) :=
    eventually_all.mpr fun i => gt_mem_nhds (M.rows i).sine
  have c : ∀ᶠ μ : ℝ in 𝓝 0, ∀ j, μ < Real.sin (M.χ j) :=
    eventually_all.mpr fun j => gt_mem_nhds (M.cols j).sine
  filter_upwards [M.L.shape.fits,M.R.shape.fits,x,y,d,r,c] with μ a b x y d r c p
  have s := (a p).small
  exact ⟨a p,b p,fun i => x i p,fun j => y j p,⟨s,d.le,M.seam.back⟩,
    fun i => ⟨s,(r i).le,(M.rows i).back⟩,fun j => ⟨s,(c j).le,(M.cols j).back⟩⟩

def wrap (f : M.Fits μ) : Casing I μ where
  L := M.L.add f.L _ (left_bound (orderL I) (orderR I) _ _ _ f.L f.R f.seam f.rows)
  R := M.R.add f.R _ (right_bound (orderR I) _ f.seam f.cols)
  rows i := (M.row i).add (f.row i) _
    (fan_bound _ _ ((support .left (orderL I)).atSide (some i)) true f.L (f.row i) (f.rows i))
  cols j := (M.col j).add (f.col j) _
    (fan_bound _ _ ((support .right (orderR I)).atSide (some j)) false f.R (f.col j) (f.cols j))

#print axioms fits
#print axioms wrap
end Template
end TriangleTree.Book.Jacket
