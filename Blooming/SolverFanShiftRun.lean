import SolverFanShiftPanel
import SolverFanLinkPage
import SolverFanPlanRun

noncomputable section
namespace TriangleTree.Crossing.Strip
open Blade.Joint (Entry Link Mount NearJoint Walk universal)
open Budget
open SaddleKin (V Side coords)
open Book.Attach Balance.Zigzag
open Blade.Joint.Error (Close)
open FreeNet (Spin)
set_option maxRecDepth 4096
set_option maxHeartbeats 355000
variable {ι : Type} {a b : ι → Face} {r : ℝ} {n : ℕ}
    {C : Balance.Chain n} {d : Side} {A : Entry a}
    {X : Type} [DecidableEq X] {e : X ≃ Fin n}
    {axis origin : X → V} {input : X → ℝ} {first : X → Entry a}
open FanSample (Chart cyclic)
open FanSample.Clip (Interval Panels)
open Blade.Joint.Plan (Run)
open Blade.Joint (Shift)

namespace Page
variable (Y : Page b C d r e axis origin A input first)
    {m : ℕ} {F : FanSample.Chart m} {s : Interval} {z : cyclic F.side F.corners}
    {addr : Fin (m+1) → ι} {f g : ι → Face} {leaf : Fin (m+1) → Entry f}

def run_shift (i : X) (u : Shift f g a b r) (p : Panels r F s z g leaf)
    (initial : first i = (leaf 0).adjust a)
    (named : ∀ k, (leaf k).label = addr k)
    (width : (n:ℝ) ≤ 1/r) (size : m+1 ≤ 16) :
    Run (universal a b r) (r^47) A (Y.read.blade i) F.chain addr := by
  have k := Y.walk i
  rw [initial] at k
  exact Run.near (r := r) (ε := r^100+r^100) (D := F) (P := universal a b r) (root := A) (l := Y.read.blade i)
    (addr := addr) p.limits.small le_rfl (fun j => (leaf j).adjust a)
    named (u.panel p) k (fun j => (u.spoke_joint p j).link p.origin)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun q => q.origin) p.limits.inside (Y.room i p.limits.small width size)

#print axioms run_shift
end Page
end TriangleTree.Crossing.Strip
