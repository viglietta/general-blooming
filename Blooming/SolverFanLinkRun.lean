import SolverFanClipPanels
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
namespace Page
variable (Y : Page b C d r e axis origin A input first)
    {m : ℕ} {F : FanSample.Chart m} {s : Interval} {z : cyclic F.side F.corners}
    {addr : Fin (m+1) → ι} {leaf : Fin (m+1) → Entry a}

def run (i : X) (p : Panels r F s z b leaf) (initial : first i = leaf 0)
    (named : ∀ k, (leaf k).label = addr k)
    (width : (n:ℝ) ≤ 1/r) (size : m+1 ≤ 16) :
    Run (universal a b r) (r^47) A (Y.read.blade i) F.chain addr := by
  have k := Y.walk i
  rw [initial] at k
  have close : ∀ k, Faithful (r^100) (F.chain.face k) (leaf k).model := by
    intro j
    rw [p.shape]
    exact (p.limits.moved p.lower p.upper).faithful z j
  exact Run.near (r := r) (ε := r^100) (D := F) (P := universal a b r) (root := A) (l := Y.read.blade i)
    (addr := addr) p.limits.small (le_add_of_nonneg_right (pow_pos p.limits.small.pos 100).le)
    leaf named close k (fun j => (p.joint j).link p.origin)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun q => q.origin) p.limits.inside (Y.room i p.limits.small width size)

#print axioms run
end Page
end TriangleTree.Crossing.Strip
