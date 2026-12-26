import SolverBookHingeGo
import SolverBookHingeAxial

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
open Growth Growth.Cover Output Set
open BridgeMotion
set_option synthInstance.maxHeartbeats 100000

open HingeTurn Real
open TriangleTree.Blade (source source_spec source_cancel)
open Joint (endVal)
namespace Template.Track

structure Parallel (D : Track I) (M : Template I) (f : M.Fits μ)
    extends Validated D M f where
  root : θ = π
  left : ∀ i, ψ i = π
  right : ∀ j, χ j = π
  inside : ∃ η : ℝ, 1000*SaddleShell.radius μ ≤ η ∧ Axial D M η

namespace Parallel

variable {D : Track I} {M : Template I} {f : M.Fits μ}
    (a : Parallel D M f) {z : ℝ} {P : Point}

include a

theorem head : Layers D.L (D.west M f) (thickness μ) (thickness μ) := by
  have v := a.left_layers
  simpa only [Validated.lift,a.root,spread,sin_pi,cos_pi,mul_zero,mul_neg_one,
    zero_sub,neg_neg] using v

theorem depth (x : Bay I) (v : Height P z (thickness μ)) :
    (source M.R.E ((D.pose M f z x).f P)).2.2 = z*thickness μ := by
  have d := a.spine
  rw [a.root] at d
  cases x with
  | left _ => rw [← d.flat]; exact a.head z P v
  | right _ => rw [pose,source_cancel]; exact v
  | row i _ =>
    have b := a.row i
    rw [a.left] at b
    rw [← d.flat,← b.flat]
    exact (M.rowArm f i).flat b (D.bias_west M f) a.head z P v
  | col j _ =>
    have b := a.col j
    rw [a.right] at b
    rw [← b.flat]
    have e := (M.colArm f j).height b z P v
    simp only [spread,sin_pi,cos_pi,mul_zero,mul_neg_one,zero_sub,neg_neg] at e
    exact e

omit a in
private theorem safe {n : ℕ} {C : Mounted n} {η : ℝ}
    (p : 0 < μ) (d : 1000*SaddleShell.radius μ ≤ η)
    (x : ∀ Q ∈ C.sheet, axial M Q ≤ -η) (y : Mounted.Near C P μ) :
    axial M P ≤ 0 := by
  obtain ⟨Q,q,z⟩ := y
  linarith only [d,x Q q,z,axial_difference M P Q,SaddleShell.radius_pos p]

theorem others {x : Bay I} (h : (M.port f x).Released z P)
    (k : ∀ v, x ≠ .right v) : axial M ((D.pose M f z x).f P) ≤ 0 := by
  obtain ⟨η,d,c⟩ := a.inside
  have p := f.seam.small.1
  cases x with
  | left _ => exact safe p d c.west (nearL a.links h)
  | right v => exact (k v rfl).elim
  | row i _ => exact safe p d (c.rows i) (nearRow a.links h)
  | col j _ => exact safe p d (c.cols j) (nearCol a.links h)

#print axioms depth
#print axioms others
end Parallel
end Template.Track

namespace Grid.Source
variable {r δ : ℝ} (X : Source I r δ) (f : X.model.Fits μ)

def parallel (b : 1000*SaddleShell.radius μ ≤ r^200)
    (h : X.ready.Axial X.model (r^200)) :
    Template.Track.Parallel X.ready X.model f where
  toValidated := (X.stop f).toValidated
  root := rfl
  left := X.left_flat
  right := X.right_flat
  inside := ⟨_,b,h⟩

#print axioms parallel
end Grid.Source
end TriangleTree.Book.Jacket
