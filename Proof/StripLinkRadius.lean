import StripLinkMoves
import StripPositiveMetric

noncomputable section
namespace FreeNet.Distributed.Twelve.Hinge
open SaddleKin SaddleMount SaddleMount.DividerPose DividerTree DividerSpine
open SaddleShell
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {U : Type} [TopologicalSpace U]

namespace Travel
open SaddleMount.Strip.Positive

def gap (p q : Point) := sep (Frame.xyz p) (Frame.xyz q)
def rad (p : Point) := len (Frame.xyz p)

theorem nn (p q : Point) : 0 ≤ gap p q := sep_nonneg _ _
theorem square (p q : Point) : gap p q ^ 2 = sqDist p q := sep_sq _ _
theorem swap (p q : Point) : gap p q = gap q p := sep_comm _ _
theorem via (p q r : Point) : gap p r ≤ gap p q + gap q r := triangle _ _ _
theorem size (p q : Point) : gap p q ≤ rad p + rad q := sub_le _ _
theorem bound (p q : Point) : rad p ≤ gap p q + rad q := norm_diff _ _

theorem preserve {f : Point → Point} (h : Rigid f) (p q : Point) :
    gap (f p) (f q) = gap p q := by
  apply (sq_eq_sq₀ (nn _ _) (nn _ _)).mp
  rw [square,square,h]

theorem drift (A B : Placement U) {o : Point} {t} (e : B.f t o = A.f t o)
    (x : Point) : rad ((A.f t).symm (B.f t x)) ≤ rad x + 2*rad o := by
  apply (bound _ o).trans
  rw [← preserve (A.rigid t),Homeomorph.apply_symm_apply,← e,preserve (B.rigid t)]
  linarith only [size x o]

theorem deviation (c : Carrier) (A B G : Placement U) (x : Point) (t : U) :
    let y := (A.f t).symm (B.f t x)
    gap ((Placement.adjust c A B G).f t x) (B.f t x) ≤
    gap (c.f x) x + gap (c.f y) y + gap (G.f t y) (A.f t y) := by
  intro y
  rw [Placement.adjust_apply]
  apply (via _ (G.f t y) _).trans
  apply add_le_add
  · rw [preserve (G.rigid t),← preserve c.isom,Homeomorph.apply_symm_apply]
    apply (via _ y _).trans
    rw [show gap y (c.f y) = gap (c.f y) y from swap _ _]
    unfold y
    rw [← preserve (A.rigid t) ((A.f t).symm _) ((A.f t).symm _),
      Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply,preserve (B.rigid t)]
  · unfold y
    rw [Homeomorph.apply_symm_apply]

end Travel
end FreeNet.Distributed.Twelve.Hinge
end
