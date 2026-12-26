import SolverBookHingePrice
import SolverSampleShellGauge
import SolverBookHingePath
import SolverFanBallMass

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample Layout Spread
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {k : ℕ} {I : SingleCut.Instance k} {μ : ℝ}
open HingeTurn

open Growth Growth.Cover Output Set
open TriangleTree.Blade.Joint (Corner)
open Joint (endVal)
set_option synthInstance.maxHeartbeats 100000

open TriangleTree.Blade.Joint (ContinuousAtPoints)
open BridgeMotion
open Deform (Gap)

open Casing
open Deform (Allowed total place)

def reserveGap (μ c : ℝ) := min (thickness μ/4) (min (SaddleShell.radius μ) (c*thickness μ/38))

def endPrice (μ R g : ℝ) := Gauge.force μ R * reserveGap μ (Gauge.rate μ R g) / 16

theorem reserveGap_pos {c : ℝ} (p : 0 < μ) (a : 0 < c) : 0 < reserveGap μ c := by
  have r := SaddleShell.radius_pos p
  unfold reserveGap thickness
  positivity

theorem HingeTurn.Cost.gap {X Y P Q : Point} {c : ℝ}
    (h : Cost μ X Y P Q) (d : c ≤ dist X Y) : reserveGap μ c ≤ dist P Q := by
  rcases h with h|h|h
  · exact min_le_of_left_le (by linarith only [h])
  · exact min_le_of_right_le (min_le_of_left_le h)
  exact min_le_of_right_le (min_le_of_right_le
    (by linarith only [h,mul_le_mul_of_nonneg_right d (show 0 ≤ thickness μ from sq_nonneg _)]))

namespace Template.Track
variable {M : Template I} {f : M.Fits μ} {D : Track I}
    {u : Casing.Cut I → ℝ} {c : ℝ}

theorem move_label {α : Type} [Fintype α] {s : Set α} {v : α → ℝ} (E : Placement)
    {p q : α → Point} (x : total v = 1) (z : ∀ i ∉ s, v i = 0)
    (e : ∀ i ∈ s, E.f (p i) = q i) : place q v = E.f (place p v) := by
  rw [← Development.Frame.sum E (p:=p) x]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i ∈ s
  · exact congrArg (v i • ·) (e i h).symm
  simp only [z i h,zero_smul]

theorem mass (b : M.Room μ) (h : M.Bonded f D)
    (a : Allowed (range (net I).corners) u) (x : total u = 1) :
    ∃ i z P, (M.port f i).Released z P ∧
      place (D.location M f) u = (D.pose M f z i).f P ∧
      place (M.letgo f 1) u = (M.port f i).M.E.f P := by
  obtain ⟨_,⟨i,rfl⟩,m⟩ := a.localize
  have e : place (M.parked f) u ∈ convexHull ℝ (M.parked f '' (net I).corners i) :=
    Deform.hull_of_mass a.pos m x
  obtain ⟨z,y,p⟩ := D.landing M f b i e
  refine ⟨Bay.ofFace i,z,_,y,?_,?_⟩
  · exact (move_label (D.after M f i) x m (p:=M.parked f)
      (fun _ => D.carry M f b h i)).trans p
  have t := Station.pull_at (M.carries f b i e)
    (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)
  rw [Station.atTime,sub_self] at t
  exact (move_label (M.travel f i 1) x m (p:=M.parked f)
    (fun _ k => (M.letgo_eq f b k ⟨zero_le_one,le_rfl⟩).symm)).trans t

theorem Powered.clearance (h : Powered D M f) (r : D.Spaced M μ) (b : M.Room μ)
    (d : Gap (range (net I).corners) (M.letgo f 1) c) :
    Gap (range (net I).corners) (D.location M f) (reserveGap μ c) := by
  intro u v a e t g y
  obtain ⟨i,z,P,l,j,p⟩ := mass b h.links a g
  obtain ⟨k,w,Q,m,n,q⟩ := mass b h.links e y
  rw [j,n]
  have u' := d u v a e t g y
  rw [p,q] at u'
  exact (h.all r i k z w P Q l m).gap u'

theorem release_gap {t : ℝ} (b : M.Room μ) (a : Development.Reader.Diagram (net I))
    (e : Early (net I) (M.parked f) (fun i => M.travel f i 1) t c 1) :
    Gap (range (net I).corners) (M.letgo f 1) c := by
  have h := e.margin a.home (fun i => (a.uses i).choose_spec)
  have w : Development.Drive.positions (fun i => M.travel f i 1) a.home (M.parked f) =
      M.letgo f 1 := funext fun i => (M.letgo_eq f b (a.uses i).choose_spec
        ⟨zero_le_one,le_rfl⟩).symm
  rwa [w,mul_one] at h

#print axioms Powered.clearance
#print axioms release_gap
end Template.Track
end TriangleTree.Book.Jacket
