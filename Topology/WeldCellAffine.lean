import WeldCellBoundary

noncomputable section
namespace Welded
open SaddleShell SaddleShell.Crease SaddleShell.ActualFaces SaddleShell.DividerMotion FiniteDrawing
open ContinuousBlooming.Drawings.Integer
open ContinuousBlooming.Drawings.Integer.Triangles (solid)
open ContinuousBlooming.Drawings.Integer.Gate
open SurfaceExact.Polygon
open scoped Classical
open Set Relation Filter Topology
set_option maxHeartbeats 1100000
set_option maxRecDepth 5500


def RelativeInterior (S : Set Point) (p : Point) : Prop :=
  p ∈ S ∧ S ∈ 𝓝[↑(affineSpan ℝ S)] p

namespace LocalPlane
variable {S : Set Point} {p : Point}

def bisector (a b : Point) : AffineSubspace ℝ Point where
  carrier := {x | sqDist x a = sqDist x b}
  smul_vsub_vadd_mem' := by
    intro t x y z hx hy hz
    change sqDist (t • (x-y) + z) a = sqDist (t • (x-y) + z) b
    change sqDist x a = sqDist x b at hx
    change sqDist y a = sqDist y b at hy
    change sqDist z a = sqDist z b at hz
    simp [sqDist] at hx hy hz ⊢
    linear_combination t*hx - t*hy + hz

theorem mix_mem (A : AffineSubspace ℝ Point) {x y : Point} (hx : x ∈ A) (hy : y ∈ A)
    (t : ℝ) : mix3 x y t ∈ A := by
  rw [show mix3 x y t = t • (y-x)+x by ext <;> simp [mix3] <;> ring]
  exact A.smul_vsub_vadd_mem t hy hx hx

theorem in_plane_iff (pl : PlanarFace S) (triangle : HasTriangle S) :
    PlanarFace (insert p S) ↔ p ∈ affineSpan ℝ S := by
  constructor
  · intro q
    have u : PlanarFace (S ∪ {p}) := by rwa [union_comm,singleton_union]
    obtain ⟨x,hx,y,hy,z,hz,a,b,rfl⟩ :=
      Patch.span u triangle (show p ∈ ({p} : Set Point) by simp)
    have sx := subset_affineSpan ℝ _ hx
    exact mix_mem _ (mix_mem _ sx (subset_affineSpan ℝ _ hy) a)
      (mix_mem _ sx (subset_affineSpan ℝ _ hz) b) (1/2)
  intro hp
  obtain ⟨a,b,n,k⟩ := pl
  have sub : affineSpan ℝ S ≤ bisector a b := affineSpan_le.mpr fun _ h => k _ h
  refine ⟨a,b,n,?_⟩
  rintro x (rfl|h)
  · exact sub hp
  exact k _ h

theorem inside_iff (pl : PlanarFace S) (tr : HasTriangle S) (hp : p ∈ S) :
    Inside S p ↔ RelativeInterior S p := by
  rw [inside_eventually,RelativeInterior,mem_nhdsWithin_iff_eventually]
  constructor
  · intro g
    exact ⟨hp,g.mono fun _ k i => k ((in_plane_iff pl tr).mpr i)⟩
  rintro ⟨_,h⟩
  exact h.mono fun _ g k => g ((in_plane_iff pl tr).mp k)

end LocalPlane
end Welded
