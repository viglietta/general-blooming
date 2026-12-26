import StripSocketPlan
noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Schedule (build)
open SaddleMount.EffectivePlane (Plane lift err det residual meet lift_len)
open SaddleMount.ExplicitNormal (dot)
open SaddleMount.Strip.Source (rootPlane normalBits carryPlanes)
open SaddleMount.Develop (applyPath)
open SaddleMount.Strip.Positive (sep sep_nonneg triangle)
open Socket (Near RowFit LineFit weight fixed CornerFit movement asV)
open ShellScale (tiny tiny_pos tiny_anti)
open scoped Classical
set_option maxHeartbeats 410000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096
variable {m l j : ℕ} {J : SingleCut.Instance m}

def Fitted (J : SingleCut.Instance m) (l j : ℕ) :=
  ∀ i (k : Fin (sideCount J i)), LineFit (sheetBits J) (lineBits J l)
    (traceAt J j i) (originAt J j i) (referenceSide J i k.val) (sidePlane J j i k.val)

namespace Planned
variable (f : Planned J l j) (u : Fitted J l j)
include f u

theorem corner (i : Tile J) (k : Fin (sideCount J i)) :
    CornerFit (sheetBits J) (cornerBits J l) (traceAt J j i) (originAt J j i)
      (sidePlane J j i (prevId (sideCount J i) k.val)) (sidePlane J j i k.val) (label J i k.val) := by
  have b := (around (sizes J i).1 k.isLt).2.1
  have h := (reference_signed J i b).2.1
  rw [prev_next J i k.isLt] at h
  exact Socket.corner_fit (f.face i) (u i ⟨_,b⟩) (u i k) (triple_margin J i k.isLt)
    (point_fit J i k.isLt) (face_level J i k.val) h (reference_signed J i k.isLt).1
    (by unfold cornerBits;omega)

theorem transverse (i : Tile J) (k : Fin (sideCount J i)) :
    det (foldedPlane J j i) (sidePlane J j i (prevId (sideCount J i) k.val))
      (sidePlane J j i k.val) ≠ 0 := by
  rw [folded_eq]
  exact (f.corner u i k).1

theorem strict (i : Tile J) (k v : Fin (sideCount J i)) (a : v ≠ k) (b : v ≠ back k) :
    residual (sidePlane J j i v.val) (lift (vertexPoint J j i k.val)) < 0 := by
  have e : successor J i v.val ≠ k.val := by
    rw [next_step]
    intro x
    exact b ((back_step v).symm.trans (congrArg back (Fin.ext x)))
  obtain ⟨z,r⟩ := side_margin J i v.isLt k.isLt (fun x => a (Fin.ext x)) e
  rw [vertexPoint,folded_eq]
  exact (f.corner u i k).2.2 _ _ (u i v) z r

#print axioms strict
end Planned
end PairedInteger.Strip.Topology
end
