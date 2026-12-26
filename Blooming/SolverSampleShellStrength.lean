import SolverSampleShellFitted
import SolverSampleShellShift
import SolverFanGapPacket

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

open Growth Growth.Cover Output Set
open TriangleTree.Blade.Joint (Corner)
open FanSample.Deck (vertices)
set_option synthInstance.maxHeartbeats 100000

open TriangleTree.Blade.Joint.Error (Close)
open Quilt (hull)

namespace Casing
variable {C : Casing I μ} {R : ℝ}

def extent (C : Casing I μ) (R : ℝ) := ∀ z, Close (C.position z) R

theorem sized (a : C.Closed) (e : C.extent R) (x : Bay I) :
    Gauge.Sized (Bay.station C x).M R := by
  have z : (0:ℝ) ∈ UnitRange := ⟨le_rfl,zero_le_one⟩
  rcases x with l|r|⟨i,s⟩|⟨j,t⟩
  · exact fun k => e (false,leftID I k)
  · change Gauge.Sized C.R R
    intro k
    rw [← C.vertex_right a z]
    exact e (false,rightID I k)
  · change Gauge.Sized (C.rows i) R
    intro k
    rw [← C.vertex_row a z]
    exact e (false,rowID I i k)
  change Gauge.Sized (C.cols j) R
  intro k
  rw [← C.vertex_col a z]
  exact e (false,colID I j k)
end Casing

namespace Station
variable {U V : Station μ} {R u : ℝ} {x y : Point}

theorem measured (k : Gauge.Strong U V) (e : Gauge.Sized U.M R)
    (p : U.carries x) (q : V.carries y) (z : u ∈ Icc (0:ℝ) 1) :
    Gauge.force μ R * U.leverage x * u ≤ dist ((U.move u).f x) ((V.move u).f y) := by
  rw [pull_at p z,pull_at q z]
  rcases z.1.eq_or_lt with l|l
  · rw [← l,mul_zero]; exact dist_nonneg
  exact k R e _ _ _ p q ⟨l,z.2⟩

theorem upper_price (p : U.carries x) : price U.M.K (thickness μ) U.tag ≤ 2 := by
  have h := U.M.F.small
  have b := Gauge.thick h
  change Part U.M.K U.B μ (U.pull x) U.tag at p
  generalize U.tag = t at p ⊢
  rcases t with _|⟨a,i⟩
  · exact b.2.trans (by norm_num)
  have l := Gauge.lower h p.2.1
  have y : (thickness μ)^2 / (wall a (U.M.K i)).shift ≤ thickness μ := by
    rw [div_le_iff₀ (b.1.trans_le l),sq]
    exact mul_le_mul_of_nonneg_left l b.1.le
  rw [price]
  linarith only [b.2,y]

end Station

namespace Template
open Casing
variable (M : Template I) (f : M.Fits μ) (d : M.Room μ)
include d

theorem two (u : ℝ) (z : u ∈ Icc (0:ℝ) 1) (i : Skin I) (x : Cut I)
    (a : x ∈ (net I).corners i) :
    dist ((M.travel f i u).f (M.parked f x)) (M.parked f x) ≤ 2*u :=
  (M.speed_bound f d a z).trans
    (mul_le_mul_of_nonneg_right (Station.upper_price (M.carries_vertex f d a)) z.1)

#print axioms two
#print axioms Casing.sized
end Template
end TriangleTree.Book.Jacket
