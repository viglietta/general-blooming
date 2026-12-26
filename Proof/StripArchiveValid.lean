import StripArchivePlane
noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleShell SaddleShell.DividerMotion SaddleShell.ActualFaces
open FiniteDrawing
open scoped Classical
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m} {μ t : ℝ}
  {T : Tree (Tile J) μ t}

open TriangleTree.Book.Jacket.Repaired (Frame)
open ContinuousBlooming.Drawings.Integer (File embed code language)
open ContinuousBlooming.Drawings.Integer.Triangles (solid)

structure Certified (f : File) : Prop where
  rows : ∀ c ∈ f, 3 ≤ c.length ∧ c.length ≤ 12
  horizontal : ∀ i, ∀ v ∈ solid f i, v.2.2.2 = 0
  nonflat : ∀ i j, i ≠ j → (polygon (solid f) i ∩ polygon (solid f) j).Nonempty →
    ¬ PlanarFace (polygon (solid f) i ∪ polygon (solid f) j)
  valence : ∀ p, {i | p ∈ polygon (solid f) i}.ncard ≤ 4
  realization : ∃ (n : ℕ) (I : SingleCut.Instance n) (u v : ℝ)
    (S : Tree (Tile I) u v) (X : DividerTree.Slabs.Actual (build I).D.mount S)
    (U : Frame) (e : Fin (embed f).length ≃ X.layout.Face),
    Valid S.solid S.skin X.polygon ∧ X.StrictDrawing ∧
    (∀ i, polygon (solid f) i = U.f '' X.polygon (e i)) ∧
    ∀ i w, w ∈ solid f i ↔ ∃ p ∈ vertices (X.polygon (e i)), w = (U.f p,U.f (X.net (e i) p))

namespace Archive
variable (B : Archive T) (U : Frame) {f : File} (q : Same (solid f) (U.rows B.corners))

theorem image_eq (i : Fin (embed f).length) :
    polygon (solid f) i = U.f '' B.X.polygon (q.labels i) := by
  rw [q.polygon_eq,U.body,B.whole]

include q
theorem sharp (i j : Fin (embed f).length) (ne : i ≠ j)
    (c : (polygon (solid f) i ∩ polygon (solid f) j).Nonempty) :
    ¬ PlanarFace (polygon (solid f) i ∪ polygon (solid f) j) := by
  rw [B.image_eq U q,B.image_eq U q,U.inter] at c
  rw [B.image_eq U q,B.image_eq U q,← Set.image_union]
  rintro ⟨p,r,h,l⟩
  refine B.geometry.nonflat _ _ (q.labels.injective.ne ne) (Set.image_nonempty.mp c)
    ⟨U.f.symm p,U.f.symm r,U.f.symm.injective.ne h,?_⟩
  intro x hx
  apply mul_left_cancel₀ U.pos.ne'
  rw [←U.sq,←U.sq,Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply]
  exact l _ ⟨_,hx,rfl⟩

theorem few (p : Point) : {i | p ∈ polygon (solid f) i}.ncard ≤ 4 := by
  obtain ⟨x,rfl⟩ := U.f.surjective p
  have e : {i | U.f x ∈ polygon (solid f) i} =
      q.labels.symm '' {d | x ∈ B.X.polygon d} := by
    ext i
    rw [Set.mem_setOf_eq,B.image_eq U q]
    constructor
    · rintro ⟨y,a,e⟩
      obtain rfl := U.f.injective e
      exact ⟨_,a,q.labels.symm_apply_apply _⟩
    rintro ⟨d,h,rfl⟩
    rw [q.labels.apply_symm_apply]
    exact ⟨_,h,rfl⟩
  rw [e,Set.ncard_image_of_injective _ q.labels.symm.injective]
  exact (B.geometry.valence x).2

end Archive
end PairedInteger.Strip.Topology
end
