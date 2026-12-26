import StripSocketIntersection
import StripPositiveDrift

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Schedule (build)
open SaddleMount.EffectivePlane (Plane lift)
open SaddleMount.ExplicitNormal (dot)
open SaddleMount.Strip.Source (rootPlane normalBits carryPlanes)
open Socket (Near RowFit LineFit weight fixed)
open scoped Classical
set_option maxHeartbeats 310000
set_option synthInstance.maxSize 512

variable {m : ℕ} (J : SingleCut.Instance m)

def originAt (j : ℕ) (i : Tile J) := rootPlane (rawFace J i) (accuracy J j)
def traceAt (j : ℕ) (i : Tile J) := march J j (Sum.elim id (owner J) i)
def cornerBits (l : ℕ) := Measured.errorBits J l+3*sheetBits J+4
def lineBits (l : ℕ) := cornerBits J l + 7*sheetBits J+4

structure Planned (l j : ℕ) : Prop where
  level : Level J l j
  budget : lineBits J l+6*rawBits J+6 ≤ j

theorem folded_eq (j : ℕ) (i : Tile J) :
    foldedPlane J j i = carryPlanes (traceAt J j i) (originAt J j i) := by
  cases i <;> rfl

namespace Planned
variable {J} {l j : ℕ} (f : Planned J l j)
include f

theorem precision : lineBits J l + 6*rawBits J + 6 ≤ accuracy J j :=
  f.budget.trans f.level.spare.1

theorem near (i : Tile J) :
    Near (normalBits (accuracy J j)+4) (rawFace J i) (originAt J j i) := by
  let k : Fin (sideCount J i) := ⟨0,by have := (sizes J i).1;omega⟩
  exact fixed (raw_nonzero J i) (face_level J i k.val)
    (rim_box f.level.room.digits k) le_rfl

theorem face (i : Tile J) :
    RowFit (sheetBits J) (lineBits J l) (rawFace J i) (originAt J j i) (weight (rawFace J i)) := by
  have p := f.precision
  exact ((f.near i).mono (show lineBits J l ≤ normalBits (accuracy J j)+4
    by unfold normalBits;omega)).row (face_fit J i) (raw_nonzero J i)

#print axioms face
end Planned
end PairedInteger.Strip.Topology
end
