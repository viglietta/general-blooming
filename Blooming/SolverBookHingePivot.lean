import SolverBookHingeTurn
import SolverSampleShellAround
import SolverSampleShellHinge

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

namespace Grid
open SaddleKin (V coords Frame)
open Front (Sound inclination)
variable {r q φ : ℝ} {a c : V} (G : Base r a c)
    {d : SaddleKin.Side} {R : Rail r} (H : Sound d R)
    {n m : ℕ} {A : Polygon n} {C : Polygon m}
    {i : Fin (n+1)} {j : Fin (m+1)} (Z : Placement) (b : Bool)

theorem Base.pivot (l : Aligned C j false) (w : Aligned A i false)
    (s t φ : ℝ) :
    Turns (G.right A).E (G.left C φ).E (A.normal i s) (C.normal j t) false φ := by
  constructor
  intro P Q e
  have z := G.left_read C φ Q
  simp only [← e,G.right_read] at z
  change plane false (A.normal _ 0) P =
    inLeaf φ (plane false (C.normal _ 0) Q).1 (plane false (C.normal _ 0) Q).2
  simpa only [w.read,l.read,show sign false = 1 from rfl,one_mul] using z

theorem pivot (u : firstAt G H b A i = 0) (v : firstAt G H b A (i+1) = 0)
    (w : 0 ≤ firstAt G H b A (i-1)) (hc : Aligned C 0 true)
    (s t q : ℝ) :
    Turns (G.support A Z b).E (leaf H Z b C q).E (A.normal i s) (C.normal 0 t)
      b (inclination d R q) := by
  constructor
  intro P Q e
  have l : (insert G.slice.place b).f P = (insert (H.place q) b).f Q := Z.injective e
  have z := Basis.section_read A i H.sectionFrame (insert G.slice.place b) b
    (same_height G H b) u v w P
  simp only [Basis.view,l] at z
  have g := z.trans (reflected H b q Q)
  change plane b (A.normal _ 0) P =
    inLeaf _ (plane b (C.normal _ 0) Q).1 (plane b (C.normal _ 0) Q).2
  simp only [hc.read,show sign true = -1 from rfl,neg_one_mul]
  exact g

open TriangleTree.Blade.Joint (ContinuousAtPoints)

theorem smooth_leaf {X : Type} [TopologicalSpace X] {F : X → Placement} {y : X → ℝ}
    (m : ContinuousAtPoints F) (v : Continuous y) :
    ContinuousAtPoints (fun x => (leaf H (F x) b C (y x)).E) := by
  intro P
  refine m.evaluate (p:=fun x => (insert (H.place (y x)) b).f P) ?_
  change Continuous (fun x => H.sectionFrame.basis.symm
    (SaddleShell.turn 0 0 (inclination d R (y x)-Real.pi) (SaddlePolygon.Ortho.swap (orient b P))))
  unfold inclination SaddleKin.angle SaddleShell.turn
  fun_prop

#print axioms Base.pivot
#print axioms pivot
#print axioms smooth_leaf
end Grid
end TriangleTree.Book.Jacket
