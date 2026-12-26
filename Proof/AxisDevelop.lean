import AxisMounted
import SolverBookReaderPlane
import AxisSelection
import IntegerTriangleDistinct

noncomputable section
namespace TriangleTree.Book.Jacket.Repaired
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FanSample Attach Comparisons Comparisons.Wing
open Clear.Order.Layout (build realized spine)
open Growth Growth.Cover Output Casing CutBook
open SaddleShell (Point)
open SaddleKin (coords)
open scoped Classical
set_option maxHeartbeats 520000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {k : ℕ} (I : SingleCut.Instance k)


open TriangleTree.Deform
open Blade.Joint (Corner unplace_transport)
open Crossing (transport HubPair)
open Clear (ambient first finish)

variable {r t : ℝ} (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))
    (b : Crossing.BoardSize I r (bound I))

open Development

theorem reverse_development {p q : Casing.Site I → Point} {d : ℝ}
    (pos : 0 < t) (small : t ≤ r^140)
    (hd : 0 < d) (g : Gap (Repaired.complex I) p d)
    (ball : BoundsBall (mesh (Repaired.complex I) p))
    (near : ∀ i, dist (q i) (p i) ≤ min (r^100/2) (d/4))
    (general : General q)
    (H : Calibration I ((build I S T).start S T b.modest t) p)
    (P : HubPair r (footL I S) (footR I T)) {l u : ℝ} (lt : l < u)
    (L : H.copy (triangles I q) (hubL I) =
      transport (Clear.ambient S T (Front.dial r (home I)) (Clear.first S T t) (.inl none))
      (P.left l u))
    (R : H.copy (triangles I q) (hubR I) =
      transport (Clear.ambient S T (Front.dial r (home I)) (Clear.first S T t) (.inr none))
      (P.right l u))
    (m : Reader.Rows (disk I) (q ∘ Casing.sew I) (triangles I q))
    (rule : SaddleShell.ContactPolicy)
    (motion : FiniteDrawing.Motion (Output.data (triangles I q)
      (Address.terminal m.linkage (triangles I q))) rule) : I.canReverse := by
  let f := triangles I q
  let z := Address.terminal m.linkage f
  have a₁ : ∀ i c, Corner.get c (f i) = q (sewn I i c) := by
    intro i c
    cases c <;> rfl
  have a₂ : ∀ i j c l, labels I i c = labels I j l → c.get (z i) = l.get (z j) :=
    fun _ _ _ _ s => m.correspondence s
  let F := H.selectRepaired ((build I S T).stop S T b.modest) a₁ (apex_unique I) a₂
  obtain ⟨n,w,positive,plane⟩ := m.planar
  have flat (i : Tag I) (v : Corner) : Spine.ip n (v.get (H.copy z i)) = w := by
    rw [H.get]
    exact plane _ _
  exact read_motion I S T b (markers I) pos small hd g ball near general F P lt L R
    positive flat rule motion

#print axioms reverse_development
end TriangleTree.Book.Jacket.Repaired
end
