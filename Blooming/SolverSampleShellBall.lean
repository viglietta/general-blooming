import SolverSampleShellClosed
import SolverSampleShellRoom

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

namespace Template
open Filter Set Topology
variable (M : Template I)

structure Spaced (D : ∀ {n m}, Mounted n → Mounted m → Prop) : Prop where
  rows : ∀ i j, i ≠ j → D (M.row i) (M.row j)
  cols : ∀ i j, i ≠ j → D (M.col i) (M.col j)
  west : ∀ i, D (M.row i) M.R
  east : ∀ j, D M.L (M.col j)
  cross : ∀ i j, D (M.row i) (M.col j)

def Clear := M.Spaced (fun {_ _} A C => Disjoint A.sheet C.sheet)
def Room (μ : ℝ) := M.Spaced (fun {_ _} A C => Mounted.Gap A C μ)

theorem room (l : M.Clear) : ∀ᶠ μ : ℝ in 𝓝 0, M.Room μ := by
  have a : ∀ᶠ μ : ℝ in 𝓝 0, ∀ i j, i ≠ j → Mounted.Gap (M.row i) (M.row j) μ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases z : i = j
    · exact Eventually.of_forall fun _ p => (p z).elim
    exact (Mounted.gap (l.rows i j z)).mono fun _ v _ => v
  have b : ∀ᶠ μ : ℝ in 𝓝 0, ∀ i j, i ≠ j → Mounted.Gap (M.col i) (M.col j) μ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases z : i = j
    · exact Eventually.of_forall fun _ p => (p z).elim
    exact (Mounted.gap (l.cols i j z)).mono fun _ v _ => v
  have x := eventually_all.mpr fun i => Mounted.gap (l.west i)
  have y := eventually_all.mpr fun j => Mounted.gap (l.east j)
  have z := eventually_all.mpr fun i => eventually_all.mpr fun j => Mounted.gap (l.cross i j)
  filter_upwards [a,b,x,y,z] with μ a b x y z
  exact ⟨a,b,x,y,z⟩

theorem apart (f : M.Fits μ) (a : M.Room μ) : (M.wrap f).Apart where
  rows i j z := (a.rows i j z).apart
    (h:=((M.wrap f).rows i).F.bounded) (k:=((M.wrap f).rows j).F.bounded)
  cols i j z := (a.cols i j z).apart
    (h:=((M.wrap f).cols i).F.bounded) (k:=((M.wrap f).cols j).F.bounded)
  west i := (a.west i).apart
    (h:=((M.wrap f).rows i).F.bounded) (k:=((M.wrap f).R).F.bounded)
  east j := (a.east j).apart
    (h:=((M.wrap f).L).F.bounded) (k:=((M.wrap f).cols j).F.bounded)
  cross i j := (a.cross i j).apart
    (h:=((M.wrap f).rows i).F.bounded) (k:=((M.wrap f).cols j).F.bounded)

theorem ball (l : M.Clear) : ∀ᶠ μ : ℝ in 𝓝 0, 0 < μ →
    ∃ f : M.Fits μ, M.Room μ ∧ Deform.BoundsBall (M.wrap f).carrier := by
  filter_upwards [M.fits,M.room l] with μ x a w
  exact ⟨x w,a,M.closed_ball (x w) (M.apart _ a)⟩

#print axioms ball
end Template
end TriangleTree.Book.Jacket
