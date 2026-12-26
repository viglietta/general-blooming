import SolverBookHingePositive
import SolverSampleShellScreen
import SolverWingSeparated
import SolverSmallRoute

noncomputable section
namespace TriangleTree.Book.Jacket.Grid
open SaddleShell
open SaddleKin (V coords)
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FanSample Attach Comparisons Comparisons.Wing
open FanSample.Clip (Interval)
open Clear.Order.Layout (corner upper)
open scoped Classical
set_option maxHeartbeats 255000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {k : ℕ} {I : SingleCut.Instance k} {r δ : ℝ}

open Growth.Cover (net)
open Crossing (BoardSize row_mass)
open Development.Address (chart)
open Deform (Gap)

namespace Source
variable {μ H R g : ℝ}

theorem room_for_turn (p : μ ∈ Set.Ioo (0:ℝ) (1/100)) (u : μ ≤ r^200/1000) :
    1000 * SaddleShell.radius μ ≤ r^200 := by
  have a : μ^10 ≤ μ^3 :=
    pow_le_pow_of_le_one p.1.le (by linarith only [p.2]) (by decide)
  have z : SaddleShell.radius μ ≤ μ := (div_le_iff₀ (sq_pos_of_pos p.1)).mpr
    (a.trans_eq (by ring))
  exact (mul_le_mul_of_nonneg_left z (by norm_num)).trans
    ((mul_comm _ _).le.trans ((le_div_iff₀ (by norm_num : (0:ℝ)<1000)).mp u))

theorem available (X : Source I r δ)
    (k : X.file = Clear.Order.Layout.build I X.S X.T) (b : BoardSize I r H)
    (f : X.model.Fits μ) (h : X.Free μ) (u : μ ≤ r^200/1000)
    (m : 0 < R) (n : 0 < g) (e : (X.model.wrap f).extent R)
    (l : Gap (Casing.complex I) (X.model.wrap f).position g) :
    Nonempty (SmallTest.Route (X.model.wrap f) 2 (Gauge.rate μ R g) (endPrice μ R g)) := by
  have w := room_for_turn f.seam.small u
  have a : X.ready.Axial X.model (r^200) :=
    X.axial k (row_mass X.S b) (Clear.finish X.S X.T) Real.pi
  obtain ⟨Q,⟨D⟩,c,d⟩ := X.passage f h w a m n e l (chart I)
  exact ⟨⟨μ^10,thickness μ,Q,D,fun _ => c,d⟩⟩

#print axioms room_for_turn
#print axioms available
end Source
end TriangleTree.Book.Jacket.Grid
