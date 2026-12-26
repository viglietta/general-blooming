import DividerSpineInvariantOffsets
import DividerSpineInvariantInput

noncomputable section
namespace FreeNet.Distributed.Twelve.Scheme
open SaddleShell SaddleShell.DividerMotion DividerTree.Slabs
open scoped Classical
set_option maxHeartbeats 180000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r D μ η δ η' δ' : ℝ}
    {Z : Scheme I} {S : Scale I r D} {A B : Z.Joints S}

namespace Joints.SameStart
private theorem plate_ext {t : ℝ} {k : ℕ} {K L : Fin (k+1) → Side}
    {E F : Placement} {fixed fixed2 : Option (Fin (k+1))}
    {a : Panel K μ} {b : Panel L μ} {ht : 0 < t} {hs : t ≤ radius μ/2}
    {fa : Panel.Bridge K fixed} {fb : Panel.Bridge L fixed2}
    (e : K = L) (f : E = F) (w : fixed = fixed2) :
    (⟨k,K,a,ht,hs,E,fixed,fa⟩ : Plate μ t) = ⟨k,L,b,ht,hs,F,fixed2,fb⟩ := by
  subst L F fixed2
  rfl

def pinned (A : Z.Joints S) (i : Tile I) : Option (Z.planar S i).Edge := A.build.fixed i

theorem pinned_first (A : Z.Joints S) : pinned A (root I) = some (Z.spare S) := A.build.fixed_hub
theorem pinned_no (A : Z.Joints S) (i : Tile I) (e : i ≠ root I) :
    pinned A i = none := A.build.fixed_other i e

theorem pinned_eq (A B : Z.Joints S) (i : Tile I) : pinned A i = pinned B i := by
  by_cases he : i = root I
  · subst i; rw [pinned_first,pinned_first]
  · rw [pinned_no _ _ he,pinned_no _ _ he]

variable (h : A.SameStart B)
include h

theorem plate (g : A.build.Good μ η δ) (k : B.build.Good μ η' δ') (i : Tile I) :
    g.tree.plate i = k.tree.plate i := by
  let u : ℕ := (Z.planar S i).polygon.n (Z.planar S i).start
  have f : (A.build.panel i).frame = (B.build.panel i).frame :=
    congrArg Original.frame (h.panel i)
  exact plate_ext (k := u) (μ := μ) (K := sides A μ i) (L := sides B μ i)
    (E := (A.build.panel i).frame) (F := (B.build.panel i).frame)
    (a := (g.plate i).F) (b := (k.plate i).F)
    (ht := (g.plate i).thick) (hs := (g.plate i).small) (fixed := pinned A i) (fixed2 := pinned B i)
    (fa := (g.plate i).legal) (fb := (k.plate i).legal) (h.K μ i) f (pinned_eq A B i)

#print axioms plate
end Joints.SameStart
end FreeNet.Distributed.Twelve.Scheme
