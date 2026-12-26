import StripArchiveUnique
import DividerMotionIncidenceDegree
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

def Corners (f : File) :=
  ∀ p, (∃ i, IsCorner (polygon (solid f) i) p) →
    ({i | p ∈ polygon (solid f) i}.ncard = 3 ∨ {i | p ∈ polygon (solid f) i}.ncard = 4) ∧
    ∀ i, p ∈ polygon (solid f) i → IsCorner (polygon (solid f) i) p

namespace Archive
variable (B : Archive T) (U : Frame) {f : File} (q : Same (solid f) (U.rows B.corners))

theorem corner_iff (x : Point) (V : Set Point) :
    IsCorner (U.f '' V) (U.f x) ↔ IsCorner V x := by
  constructor
  · rintro ⟨⟨w,hw,hx⟩,e⟩
    obtain rfl := U.f.injective hx
    refine ⟨hw,?_⟩
    intro p hp r hr s hs z
    obtain ⟨a,b⟩ := e _ ⟨p,hp,rfl⟩ _ ⟨r,hr,rfl⟩ s hs (by rw [←U.mix,z])
    exact ⟨U.f.injective a,U.f.injective b⟩
  rintro ⟨h,e⟩
  refine ⟨⟨_,h,rfl⟩,?_⟩
  rintro _ ⟨p,hp,rfl⟩ _ ⟨r,hr,rfl⟩ s hs z
  rw [←U.mix] at z
  obtain ⟨a,b⟩ := e p hp r hr s hs (U.f.injective z)
  exact ⟨congrArg U.f a,congrArg U.f b⟩

include q in
theorem degrees (g : T.Matched) : Corners f := by
  rintro p ⟨i,hp⟩
  obtain ⟨x,rfl⟩ := U.f.surjective p
  rw [B.image_eq U q,corner_iff] at hp
  have h : ∃ d, IsCorner (B.X.polygon d) x := ⟨_,hp⟩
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
  refine ⟨B.X.vertex_degree B.physical g B.folded h,?_⟩
  intro j hj
  rw [B.image_eq U q] at hj ⊢
  obtain ⟨y,hy,w⟩ := hj
  obtain rfl := U.f.injective w
  exact (corner_iff U _ _).mpr (B.X.incident_corner B.physical B.folded h _ hy)

#print axioms degrees
end Archive
end PairedInteger.Strip.Topology
end
