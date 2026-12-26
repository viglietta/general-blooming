import GateGeoFacts
noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate
open Complexity FiniteDrawing SaddleShell SaddleShell.DividerMotion SaddleShell.ActualFaces
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 410000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096

open Set
variable {α : Type} {D : Data α} {p q : Point × Point} {i j : α}

def edge (p q : Point) := (fun t => mix3 p q t) '' UnitRange

theorem edge_symm (x y : Point) : edge x y = edge y x := by
  have e (x y : Point) : edge x y ⊆ edge y x := by
    rintro _ ⟨t,h,rfl⟩
    refine ⟨1-t,⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩,?_⟩
    ext <;> simp [mix3] <;> ring
  exact Subset.antisymm (e x y) (e y x)

theorem edge_ends (x y : Point) : x ∈ edge x y ∧ y ∈ edge x y :=
  ⟨⟨0,⟨le_rfl,zero_le_one⟩,by simp [mix3]⟩,
    ⟨1,⟨zero_le_one,le_rfl⟩,by simp [mix3]⟩⟩

theorem edge_convex (x y : Point) : Convex ℝ (edge x y) := by
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ a b ha hb e
  refine ⟨a*u+b*v,convex_Icc _ _ hu hv ha hb e,?_⟩
  ext <;> simp [mix3]
  · linear_combination -x.1*e
  · linear_combination -x.2.1*e
  linear_combination -x.2.2*e

theorem extreme_edge {x y z : Point} {S : Set Point} (c : IsCorner S z)
    (m : z ∈ edge x y) (a : x ∈ S) (b : y ∈ S) : z = x ∨ z = y := by
  obtain ⟨t,h,rfl⟩ := m
  rcases h.1.eq_or_lt with y|l
  · left
    simp [←y,mix3]
  rcases h.2.eq_or_lt with v|r
  · right
    simp [v,mix3]
  exact Or.inl (c.2 _ a _ b _ ⟨l,r⟩ rfl).1.symm

theorem edge_of_two {S T : Set Point} {x y : Point} (m : CommonFace S T)
    (n : x ≠ y) (a : IsCorner S x) (b : IsCorner S y) (c : x ∈ T) (d : y ∈ T) :
    S ∩ T = edge x y := by
  have u : x ∈ S ∩ T := ⟨a.1,c⟩
  have v : y ∈ S ∩ T := ⟨b.1,d⟩
  rcases m.2.2 with l|⟨p,h,_⟩|⟨p,q,_,e,g,j,_⟩
  · rw [l] at u
    contradiction
  · rw [h] at u v
    exact (n ((mem_singleton_iff.mp u).trans (mem_singleton_iff.mp v).symm)).elim
  rw [e] at u v
  change S ∩ T = edge p q at e
  rcases extreme_edge a u g.1 j.1 with rfl|rfl <;>
    rcases extreme_edge b v g.1 j.1 with rfl|rfl
  · contradiction
  · exact e
  · exact e.trans (edge_symm _ _)
  contradiction

theorem targets_set (D : Data α) (i : α) :
    (↑(targets D i) : Set Point) = points D true i := by simp [targets,points]

theorem small_hinge (n : i ≠ j) :
    ¬ hinge D i j ↔ (points D true i ∩ points D true j).Subsingleton := by
  rw [←targets_set,←targets_set,←Finset.coe_inter,←Finset.card_le_one_iff_subsingleton,
    hinge,and_iff_right n]
  omega

theorem first_full {v : Point × Point} (h : v ∈ joined D i) : v.1 ∈ polygon D i := by
  rw [←first_image]; exact ⟨v,h,rfl⟩

theorem second_full {v : Point × Point} (h : v ∈ joined D i) : v.2 ∈ sheet D true i := by
  rw [←last_image]; exact ⟨v,h,rfl⟩

theorem full_start {x : Point} (h : x ∈ polygon D i) : ∃ y, (x,y) ∈ joined D i := by
  rw [←first_image] at h
  obtain ⟨⟨_,q⟩,m,rfl⟩ := h
  exact ⟨q,m⟩

theorem full_end {y : Point} (h : y ∈ sheet D true i) : ∃ x, (x,y) ∈ joined D i := by
  rw [←last_image] at h
  obtain ⟨⟨p,_⟩,m,rfl⟩ := h
  exact ⟨p,m⟩

theorem paired_mix (a : p ∈ joined D i) (b : q ∈ joined D i) {t : ℝ} (l : t ∈ UnitRange) :
    (mix3 p.1 q.1 t,mix3 p.2 q.2 t) ∈ joined D i :=
  convex_convexHull ℝ _ a b (sub_nonneg.mpr l.2) l.1 (sub_add_cancel 1 t)

namespace Surface
variable (h : Surface D)
include h

theorem edge_iff (a : p ∈ joined D i) (b : q ∈ joined D i) {x y : Point}
    (c : (x,y) ∈ joined D i) : x ∈ edge p.1 q.1 ↔ y ∈ edge p.2 q.2 := by
  constructor
  · rintro ⟨t,w,e⟩
    exact ⟨t,w,(h.matched (paired_mix a b w) c).mp e⟩
  rintro ⟨t,w,e⟩
  exact ⟨t,w,(h.matched (paired_mix a b w) c).mpr e⟩

theorem edge_proper (a : p ∈ joined D i) (b : q ∈ joined D i)
    (u : ProperFace (polygon D i) (edge p.1 q.1)) :
    ProperFace (sheet D true i) (edge p.2 q.2) := by
  refine ⟨⟨?_,?_⟩,edge_convex _ _,?_⟩
  · rintro _ ⟨t,w,rfl⟩
    exact second_full (paired_mix a b w)
  · intro g
    apply u.1.2
    intro x l
    obtain ⟨y,c⟩ := full_start l
    exact (h.edge_iff a b c).mpr (g (second_full c))
  intro y v z w t l m
  obtain ⟨x,e⟩ := full_end v
  obtain ⟨r,d⟩ := full_end w
  have f := (h.edge_iff a b (paired_mix e d ⟨l.1.le,l.2.le⟩)).mpr m
  obtain ⟨o,k⟩ := u.2.2 x (first_full e) r (first_full d) t l f
  exact ⟨(h.edge_iff a b e).mp o,(h.edge_iff a b d).mp k⟩

theorem nontrivial (i : α) : ¬ (sheet D true i).Subsingleton := by
  obtain ⟨x,m,y,w,_,_,n,_⟩ := h.three i
  obtain ⟨_,e⟩ := full_start m
  obtain ⟨_,d⟩ := full_start w
  exact fun t => n ((h.matched e d).mpr (t (second_full e) (second_full d)))

#print axioms edge_proper
end Surface
end ContinuousBlooming.Drawings.Integer.Gate
end
