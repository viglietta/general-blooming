import WeldCellLocal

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

def wholeFace (f : File) (i : Rows f) : Set Point :=
  {q | ∃ j, sameFace f i j ∧ q ∈ polygon (solid f) j}

theorem cell_subset {f : File} {i j : Rows f} (h : sameFace f i j) :
    polygon (solid f) j ⊆ wholeFace f i := fun _ hp => ⟨j,h,hp⟩

namespace Valid

variable (h : Valid f)
include h

theorem third_corner (n : i ≠ j) (a : x ∈ common (solid f) i j)
    (b : y ∈ common (solid f) i j) (xy : x ≠ y) :
    ∃ z ∈ corners (solid f) i, x ≠ z ∧ y ≠ z := by
  have k := (of_welded h)
  have ax := (Finset.mem_inter.mp a).1
  obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp
    (show 1 < (Gate.star (solid f) i x).card by rw [h.closed.twice _ _ ax]; decide)
  obtain ⟨l,hl,d⟩ : ∃ l ∈ Gate.star (solid f) i x, j ≠ l := by
    by_cases q : j = u
    · exact ⟨v,hv,q.symm ▸ ne⟩
    exact ⟨u,hu,q⟩
  obtain ⟨jl,xl⟩ := (Finset.mem_filter.mp hl).2
  obtain ⟨z,hz,xz,_,same⟩ := k.other jl (Finset.mem_inter.mpr ⟨ax,xl⟩)
  refine ⟨z,(Finset.mem_inter.mp hz).1,xz,?_⟩
  rintro rfl
  have ij : joint (solid f) i j := ⟨n,Finset.one_lt_card.mpr ⟨x,a,y,b,xy⟩⟩
  exact d (h.closed.pairs i j l ij jl ((h.sharedEnds n a b xy).1.trans same.symm))

theorem seam_inside (sj : seam f i j) (edge : openSide f i j p) : Inside (wholeFace f i) p := by
  obtain ⟨a,ax,b,bx,ab,t,ht,rfl⟩ := edge
  obtain ⟨ai,aj⟩ := Finset.mem_inter.mp ax
  obtain ⟨bi,bj⟩ := Finset.mem_inter.mp bx
  have ma := h.cornerAt.mp ai
  have mb := h.cornerAt.mp bi
  have na := h.cornerAt.mp aj
  have nb := h.cornerAt.mp bj
  have n := sj.1.1
  obtain ⟨c,ci,ac,bc⟩ := h.third_corner n ax bx ab
  obtain ⟨d,dj,ad,bd⟩ := h.third_corner n.symm (Finset.mem_inter.mpr ⟨aj,ai⟩)
    (Finset.mem_inter.mpr ⟨bj,bi⟩) ab
  have mc := h.cornerAt.mp ci
  have nd := h.cornerAt.mp dj
  obtain ⟨z,l,r⟩ := normal (sub_ne_zero.mpr ab.symm) (not_line ma mb mc ab ac bc)
  have ev := LocalPlane.near_half (convex_convexHull ..) ma mb mc ab ac bc ht rfl l r
  have sub : polygon (solid f) i ⊆ wholeFace f i := cell_subset Relation.ReflTransGen.refl
  have sub' : polygon (solid f) j ⊆ wholeFace f i := cell_subset (.single sj)
  let w := mix3 a b t
  have hi : w ∈ polygon (solid f) i :=
    mix_in (convex_convexHull ..) ma.1 mb.1 ⟨ht.1.le,ht.2.le⟩
  have hj : w ∈ polygon (solid f) j :=
    mix_in (convex_convexHull ..) na.1 nb.1 ⟨ht.1.le,ht.2.le⟩
  have sign : dot3 z (d-a) < 0 := by
    by_contra! bad
    obtain ⟨u,hu,m⟩ := LocalPlane.near_mix ev d
    have v : mix3 w d u ∈ polygon (solid f) j :=
      mix_in (convex_convexHull ..) hj nd.1 ⟨hu.1.le,hu.2.le⟩
    have v' : mix3 w d u ∈ polygon (solid f) i := by
      apply m (LocalPlane.subset sj.2 (insert_subset (.inr v) subset_union_left))
      have eq : dot3 z (mix3 w d u-a) = u*dot3 z (d-a) := by
        simp [w,mix3,dot3] at l ⊢
        linear_combination ((1-u)*t)*l
      rw [eq]
      exact mul_nonneg hu.1.le bad
    have l' := (h.exactJoint i j n).2.1.2.2 w hj d nd.1 u hu ⟨v',v⟩
    have mem := l'.2
    rw [(h.sharedEnds n ax bx ab).2] at mem
    exact (extreme_edge nd mem na.1 nb.1).elim ad.symm bd.symm
  have nz : dot3 (-z) (b-a) = 0 := by simp [dot3] at l ⊢; linarith
  have dz : 0 < dot3 (-z) (d-a) := by simp [dot3] at sign ⊢; linarith
  have ev' := LocalPlane.near_half (convex_convexHull ..) na nb nd ab ad bd ht rfl nz dz
  apply LocalPlane.inside_eventually.mpr
  filter_upwards [ev,ev'] with y f1 f2
  intro pl
  rcases le_total 0 (dot3 z (y-a)) with u|u
  · exact sub (f1 (LocalPlane.subset pl (insert_subset_insert sub)) u)
  apply sub' (f2 (LocalPlane.subset pl (insert_subset_insert sub')) _)
  simp [dot3] at u ⊢
  linarith

theorem inside_of_interiorPoint (hp : p ∈ polygon (solid f) i) (u : interiorPoint f i p) :
    Inside (wholeFace f i) p := by
  rcases (h.interior_iff hp).mp u with s|⟨j,k,o⟩
  · exact LocalPlane.inside_mono ((of_welded h).inside_of_single hp s)
      (cell_subset Relation.ReflTransGen.refl)
  exact h.seam_inside k o

end Valid
end Welded
