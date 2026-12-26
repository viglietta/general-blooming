import WeldCellAffine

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

variable {f : File} {i j k : Rows f} {p x y : Point}

theorem reverse_chain (s : sameFace f i j) : sameFace f j i := by
  unfold sameFace at s ⊢
  induction s with
  | refl => exact .refl
  | @tail a b _ e ih =>
    apply ReflTransGen.head _ ih
    exact ⟨⟨e.1.1.symm,by rw [common,Finset.inter_comm]; exact e.1.2⟩,
      by rw [union_comm]; exact e.2⟩

theorem face_eq (s : sameFace f i j) : wholeFace f i = wholeFace f j := by
  ext q
  constructor
  · rintro ⟨k,m,hk⟩
    exact ⟨k,ReflTransGen.trans (reverse_chain s) m,hk⟩
  rintro ⟨k,m,hk⟩
  exact ⟨k,ReflTransGen.trans s m,hk⟩

namespace Valid

variable (h : Valid f)
include h

theorem cell_interior (hp : p ∈ polygon (solid f) i) :
    single (solid f) p i ↔ RelativeInterior (polygon (solid f) i) p :=
  ((of_welded h).single_iff_inside hp).trans
    (LocalPlane.inside_iff (h.cells i).1 (h.cells i).2.1 hp)

theorem interiorPoint_iff_relative (hp : p ∈ polygon (solid f) i) :
    interiorPoint f i p ↔ RelativeInterior (wholeFace f i) p := by
  have sub : polygon (solid f) i ⊆ wholeFace f i := cell_subset Relation.ReflTransGen.refl
  have triangle : HasTriangle (wholeFace f i) := by
    obtain ⟨x,hx,y,hy,z,hz,k⟩ := (h.cells i).2.1
    exact ⟨x,sub hx,y,sub hy,z,sub hz,k⟩
  exact (h.relative_interior hp).trans (LocalPlane.inside_iff (patch_planar h i) triangle (sub hp))

theorem relative_iff (i : Rows f) (p : Point) :
    RelativeInterior (wholeFace f i) p ↔ p ∈ wholeFace f i ∧ interiorPoint f i p := by
  constructor
  · intro hq
    obtain ⟨j,s,m⟩ := hq.1
    refine ⟨hq.1,?_⟩
    rw [face_eq s] at hq
    intro k hk
    exact ReflTransGen.trans s ((h.interiorPoint_iff_relative m).mpr hq k hk)
  rintro ⟨⟨j,s,m⟩,only⟩
  rw [face_eq s]
  exact (h.interiorPoint_iff_relative m).mp fun k hk => ReflTransGen.trans (reverse_chain s) (only k hk)

theorem relative_decomposition (i : Rows f) (p : Point) :
    RelativeInterior (wholeFace f i) p ↔
      (∃ j, sameFace f i j ∧ RelativeInterior (polygon (solid f) j) p) ∨
      ∃ j k, sameFace f i j ∧ seam f j k ∧ openSide f j k p := by
  constructor
  · intro u
    obtain ⟨j,s,m⟩ := u.1
    rw [face_eq s] at u
    rcases (h.interior_iff m).mp ((h.interiorPoint_iff_relative m).mpr u) with a|⟨k,b,c⟩
    · exact .inl ⟨j,s,(h.cell_interior m).mp a⟩
    exact .inr ⟨j,k,s,b,c⟩
  rintro (⟨j,s,m⟩|⟨j,k,s,b,c⟩) <;> rw [face_eq s]
  · exact (h.interiorPoint_iff_relative m.1).mp ((h.interior_iff m.1).mpr
      (.inl ((h.cell_interior m.1).mpr m)))
  have mp : p ∈ polygon (solid f) j := by
    obtain ⟨x,ax,y,ay,_,t,ht,rfl⟩ := c
    exact mix_in (convex_convexHull ..) (h.cornerAt.mp (Finset.mem_inter.mp ax).1).1
      (h.cornerAt.mp (Finset.mem_inter.mp ay).1).1 ⟨ht.1.le,ht.2.le⟩
  exact (h.interiorPoint_iff_relative mp).mp ((h.interior_iff mp).mpr (.inr ⟨k,b,c⟩))

theorem vertex_not_interior (a : p ∈ corners (solid f) j) (i : Rows f) :
    ¬ RelativeInterior (wholeFace f i) p := by
  intro u
  have s := ((h.relative_iff i p).mp u).2 j (h.cornerAt.mp a).1
  rw [face_eq s] at u
  exact h.patch_not_corner ((h.interiorPoint_iff_relative (h.cornerAt.mp a).1).mpr u) a

end Valid
end Welded
