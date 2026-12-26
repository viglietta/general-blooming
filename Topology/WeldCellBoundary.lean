import WeldCellJoined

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

namespace Valid
variable (h : Valid f)
include h

theorem shared_open_segment (s : joint (solid f) i j) (l : openSide f i j p)
    (m : p ∈ polygon (solid f) k) : k = i ∨ k = j := by
  obtain ⟨a,ax,b,bx,ab,t,ht,rfl⟩ := l
  by_cases n : i = k
  · exact .inl n.symm
  have ai := (Finset.mem_inter.mp ax).1
  have bi := (Finset.mem_inter.mp bx).1
  have pa := (h.cornerAt.mp ai).1
  have pb := (h.cornerAt.mp bi).1
  have e := (h.exactJoint i k n).1.2.2 a pa b pb t ht
    ⟨mix_in (convex_convexHull ..) pa pb ⟨ht.1.le,ht.2.le⟩,m⟩
  have av := Finset.mem_inter.mpr ⟨ai,h.incidentCorner ai e.1.2⟩
  have bv := Finset.mem_inter.mpr ⟨bi,h.incidentCorner bi e.2.2⟩
  have ik : joint (solid f) i k := ⟨n,Finset.one_lt_card.mpr ⟨a,av,b,bv,ab⟩⟩
  exact .inr (h.closed.pairs i k j ik s
    ((h.sharedEnds n av bv ab).1.trans (h.sharedEnds s.1 ax bx ab).1.symm))

theorem isolated_inside (hw : Inside (wholeFace f i) p)
    (u : sameFace f i j)
    (alone : ∀ k, sameFace f i k → p ∈ polygon (solid f) k → k = j) :
    Inside (polygon (solid f) j) p := by
  have ev : ∀ᶠ w in 𝓝 p, ∀ k ∈ Finset.univ, sameFace f i k → w ∈ polygon (solid f) k → k = j := by
    apply (eventually_all_finset _).mpr
    intro k _
    by_cases m : p ∈ polygon (solid f) k
    · exact Eventually.of_forall fun _ hk _ => alone k hk m
    have closed : IsCompact (polygon (solid f) k) :=
      ((solid f k).finite_toSet.image Prod.fst).isCompact_convexHull ℝ
    have far : ∀ᶠ w in 𝓝 p, w ∉ polygon (solid f) k := closed.isClosed.isOpen_compl.mem_nhds m
    exact far.mono fun _ e _ g => (e g).elim
  apply LocalPlane.inside_eventually.mpr
  filter_upwards [ev,LocalPlane.inside_eventually.mp hw] with w eq good
  intro pl
  have full : PlanarFace (insert w (wholeFace f i)) := by
    rw [← singleton_union] at pl ⊢
    refine planar_trans pl ?_ (h.cells j).2.1
    rw [union_eq_self_of_subset_left (cell_subset u)]
    exact patch_planar h i
  obtain ⟨k,a,b⟩ := good full
  exact eq k (Finset.mem_univ k) a b ▸ b

theorem reaches_other (hw : Inside (wholeFace f i) p)
    (u : sameFace f i j) (s : joint (solid f) j k) (l : openSide f j k p) :
    sameFace f i k := by
  by_contra bad
  have own := h.isolated_inside hw u (fun _ a b =>
    (h.shared_open_segment s l b).resolve_right (fun e => bad (e ▸ a)))
  obtain ⟨a,ax,b,bx,ab,t,ht,rfl⟩ := l
  have A := (h.cornerAt.mp (Finset.mem_inter.mp ax).1).1
  have B := (h.cornerAt.mp (Finset.mem_inter.mp bx).1).1
  have C := (h.cornerAt.mp (Finset.mem_inter.mp ax).2).1
  have D := (h.cornerAt.mp (Finset.mem_inter.mp bx).2).1
  have l : t ∈ UnitRange := ⟨ht.1.le,ht.2.le⟩
  have one := ((of_welded h).single_iff_inside (mix_in (convex_convexHull ..) A B l)).mpr own
  exact s.1 (one k (mix_in (convex_convexHull ..) C D l)).symm

theorem reaches_adjacent (hw : Inside (wholeFace f i) p)
    (u : sameFace f i j) (s : joint (solid f) j k)
    (a : p ∈ common (solid f) j k) : sameFace f i k := by
  obtain ⟨q,b,n,_⟩ := (of_welded h).other s a
  obtain ⟨t,ht,hv⟩ := LocalPlane.near_mix (LocalPlane.inside_open hw) q
  exact h.reaches_other hv u s ⟨p,a,q,b,n,t,ht,rfl⟩

theorem interiorPoint_of_inside (hp : p ∈ polygon (solid f) i)
    (hw : Inside (wholeFace f i) p) : interiorPoint f i p := by
  intro k hk
  by_cases n : i = k
  · subst k; exact Relation.ReflTransGen.refl
  have m : p ∈ polygon (solid f) i ∩ polygon (solid f) k := ⟨hp,hk⟩
  have at_vertex (a : p ∈ corners (solid f) i) : sameFace f i k := by
    have link := h.links i k p a (h.incidentCorner a hk)
    clear hk n m
    induction link with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ e ih => exact h.reaches_adjacent hw ih e.1 (Finset.mem_inter.mpr e.2)
  rcases (h.exactJoint i k n).2.2 with e|⟨x,e,a,_⟩|⟨x,y,v,e,b,u,d,l,_⟩
  · rw [e] at m
    exact m.elim
  · rw [e,Set.mem_singleton_iff] at m
    subst x
    exact at_vertex (h.cornerAt.mpr a)
  have ax := h.cornerAt.mpr b
  have ay := h.cornerAt.mpr u
  have X := Finset.mem_inter.mpr ⟨ax,h.cornerAt.mpr d⟩
  have Y := Finset.mem_inter.mpr ⟨ay,h.cornerAt.mpr l⟩
  have s : joint (solid f) i k := ⟨n,Finset.one_lt_card.mpr ⟨x,X,y,Y,v⟩⟩
  rw [(h.sharedEnds n X Y v).2] at m
  obtain ⟨t,ht,g⟩ := m
  rcases ht.1.eq_or_lt with rfl|a
  · have eq : x = p := by simpa [mix3] using g
    exact at_vertex (eq ▸ ax)
  rcases ht.2.eq_or_lt with rfl|c
  · have eq : y = p := by simpa [mix3] using g
    exact at_vertex (eq ▸ ay)
  exact h.reaches_other hw Relation.ReflTransGen.refl s ⟨x,X,y,Y,v,t,⟨a,c⟩,g⟩

theorem relative_interior (hp : p ∈ polygon (solid f) i) :
    interiorPoint f i p ↔ Inside (wholeFace f i) p :=
  ⟨h.inside_of_interiorPoint hp,h.interiorPoint_of_inside hp⟩

end Valid
end Welded
