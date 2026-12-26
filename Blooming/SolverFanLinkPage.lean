import SolverFanLinkMount
import SolverFanLinkStrip
import SolverFanPlanPage

noncomputable section
namespace TriangleTree.Crossing.Strip
open Blade.Joint (Entry Link Mount NearJoint Walk universal)
open Budget
open SaddleKin (V Side coords)
open Book.Attach Balance.Zigzag
open Blade.Joint.Error (Close)
open FreeNet (Spin)
set_option maxHeartbeats 355000
variable {ι : Type} {a b : ι → Face} {r : ℝ} {n : ℕ}
    {C : Balance.Chain n} {d : Side} {A : Entry a}
    {X : Type} [DecidableEq X] {e : X ≃ Fin n}
    {axis origin : X → V} {input : X → ℝ} {first : X → Entry a}

structure Page (b : ι → Face) (C : Balance.Chain n) (d : Side) (r : ℝ)
    (e : X ≃ Fin n) (axis origin : X → V) (A : Entry a) (input : X → ℝ)
    (first : X → Entry a) where
  levels : Fin n → Entry a
  initial : ∀ h, levels (root h) = A
  supports : Diagonals b r levels
    (fun j => (supportAxis C d r j).d) (fun j => (supportAxis C d r j).o)
  brackets : ∀ i, Mount b r (levels (station (e i))) (first i) (axis i) (origin i)
    (Spin.dial (axis i) (r^27/2) (input i))
  few : ∀ i, (brackets i).strips.length ≤ 8

namespace Page
variable (Y : Page b C d r e axis origin A input first)

def read : ShadowPage (universal a b r) C d r e axis origin A input :=
  ShadowPage.along Y.supports.path Y.supports.start
    (fun i => (Y.brackets i).path (Y.supports.path (station (e i))))
    (Y.supports.joins A)
    (fun i => (Y.brackets i).joins A (Y.supports.path (station (e i))))

theorem walk (i : X) : Walk A (Y.read.blade i) (first i) := by
  have f := Y.supports.walk (station (e i))
  rw [Y.initial] at f
  exact (Y.brackets i).walk f

theorem count (i : X) : (Y.read.blade i).length ≤ n + 8 := by
  change ((Y.brackets i).path (Y.supports.path (station (e i)))).length ≤ _
  rw [Mount.count,Y.supports.length]
  have c := (station (e i)).isLt
  have t := Y.few i
  omega

theorem room (i : X) {m : ℕ} (small : SaddleMount.Pair.Small r)
    (width : (n:ℝ) ≤ 1/r) (size : m+1 ≤ 16) :
    ((Y.read.blade i).length:ℝ) + m ≤ 2/r := by
  have q : (24:ℝ) ≤ 1/r := (le_div_iff₀ small.pos).mpr (by linarith only [small.tiny])
  have z : ((Y.read.blade i).length:ℝ) + m ≤ (n:ℝ) + 24 := by
    exact_mod_cast (show (Y.read.blade i).length + m ≤ n + 24 by have := Y.count i; omega)
  linarith only [q,width,z,show 2/r = 1/r + 1/r by ring]

#print axioms read
#print axioms room
end Page
end TriangleTree.Crossing.Strip
