import SolverBookHingeTrack
import SolverSampleShellDrive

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

open Growth Growth.Cover Output
open TriangleTree.Blade (source source_cancel source_spec)
open TriangleTree.Blade.Joint (inverse ContinuousAtPoints placement_eq)
open Attach (compose)
open Template

def layer (I : SingleCut.Instance k) : Skin I → ℝ
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr ⟨p,_⟩ => Joint.endVal (select I p).1

namespace Template.Track
variable (M : Template I) (f : M.Fits μ) (D : Track I)

def pose (z : ℝ) : Bay I → Placement
  | .left _ => D.west M f z
  | .right _ => M.R.E
  | .row i _ => D.row M f z i
  | .col j _ => D.col M f z j

theorem first_pose (z : ℝ) (p : Bay I) :
    M.first.pose M f z p = (Bay.station (M.wrap f) p).M.E := by
  cases p
  · exact west_rest M f z
  · rfl
  · exact row_rest M f z _
  exact col_rest M f z _

def after (i : Skin I) : Placement :=
  compose (D.pose M f (layer I i) (Bay.ofFace i))
    (compose (inverse (M.station f i).M.E) (M.travel f i 1))

theorem enters (i : Skin I) : M.first.after M f i = M.travel f i 1 := by
  apply placement_eq
  intro P
  rw [after, first_pose]
  exact source_spec (M.station f i).M.E _

theorem fixed {i : Skin I}
    (w : ∀ p, (M.travel f i 1).f p = p) (p : Point) :
    (D.after M f i).f ((M.station f i).M.E.f p) =
    (D.pose M f (layer I i) (Bay.ofFace i)).f p := by
  change (D.pose M f _ _).f (source (M.station f i).M.E ((M.travel f i 1).f _)) = _
  rw [w,source_cancel]

theorem same_strip (p : Outer I) (j : Fin 2) :
    D.after M f (Rim.strip p j) = D.after M f (Rim.strip p 0) := rfl

theorem read (i : Skin I) {P Q : Point} (e : (M.travel f i 1).f P = (M.station f i).M.E.f Q) :
    (D.after M f i).f P = (D.pose M f (layer I i) (Bay.ofFace i)).f Q := by
  change (D.pose M f _ _).f (source (M.station f i).M.E ((M.travel f i 1).f P)) = _
  rw [e,source_cancel]

theorem read_at (i : Skin I) {P : Point} (e : (M.station f i).carries P) :
    (D.after M f i).f P = (D.pose M f (layer I i) (Bay.ofFace i)).f
      (trace (M.station f i).M.K (thickness μ) ((M.station f i).pull P) (M.station f i).tag 0) := by
  apply D.read
  have h := Station.pull_at e (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)
  rw [Station.atTime,sub_self] at h
  exact h

variable {X : Type} [TopologicalSpace X] {R : X → Track I} (h : Smooth R)

include h in
theorem Smooth.pose (z : ℝ) (p : Bay I) :
    ContinuousAtPoints (fun x => (R x).pose M f z p) := by
  cases p
  · exact h.west M f z
  · exact stand M.R.E
  · exact h.row M f z _
  exact h.col M f z _

include h in
theorem Smooth.after (i : Skin I) :
    ContinuousAtPoints (fun x => (R x).after M f i) :=
  fun _ => h.pose M f (layer I i) (Bay.ofFace i) _

#print axioms enters
#print axioms read_at
#print axioms Smooth.after
end Template.Track
end TriangleTree.Book.Jacket
