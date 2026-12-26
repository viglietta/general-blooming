import DividerMotionFaces
import SparseSidesShape

noncomputable section
namespace SaddleShell.DividerMotion
open Set
variable {ι : Type} {μ t η δ p u : ℝ} {R : Blueprint ι}

def vertices (S : Set Point) := {P | IsCorner S P}

theorem ext_eq {S V : Set Point} (he : S = convexHull ℝ V)
    (h : ∀ P ∈ V, IsCorner S P) : vertices S = V := by
  apply Subset.antisymm _ (fun P hp => h P hp)
  intro P hp
  rw [he] at hp
  exact SparseSides.extremal_mem hp

namespace Plate
variable {A : Plate μ t} (S : Panel.Sized A.K μ t) (C : Corners A.K μ)

theorem mark_corner (j : A.Edge) (hu : u = 0 ∨ u = 1) (hp : p = 0 ∨ p = 1)
    (l : A.Face) (he : (A.model S C).mark j u p ∈ l.polygon) :
    IsCorner l.polygon ((A.model S C).mark j u p) := by
  refine ⟨he,?_⟩
  rintro _ ⟨X,hx,rfl⟩ _ ⟨Y,hy,rfl⟩ s hs h
  exact (A.model S C).extreme j hu hp (Face.within hx) (Face.within hy) hs h

theorem base_hull (l : A.Face) (hp : p = 0 ∨ p = 1)
    (hl : l.region = {P | P ∈ cell A.K ∧ P.2.2 = p}) :
    l.polygon = convexHull ℝ ((A.model S C).baseCorners p) := by
  let M := A.model S C
  have hh : p ∈ UnitRange := by rcases hp with rfl|rfl <;> simp [UnitRange]
  apply Subset.antisymm
  · rintro _ ⟨P,hP,rfl⟩
    rw [hl] at hP
    have hv := M.slice_hull hP.1
    rw [show P.2.2 = p from hP.2] at hv
    exact hv
  · apply convexHull_min _ l.convex
    rw [Face.polygon,hl]
    rintro _ (⟨j,rfl⟩|⟨j,rfl⟩)
    · exact ⟨M.A.edge j 0 p,⟨(M.A.edge_on M.F j ⟨le_rfl,zero_le_one⟩ hh).1,rfl⟩,rfl⟩
    · exact ⟨M.A.edge j 1 p,⟨(M.A.edge_on M.F j ⟨zero_le_one,le_rfl⟩ hh).1,rfl⟩,rfl⟩

theorem base_vertices (l : A.Face) (hp : p = 0 ∨ p = 1)
    (hl : l.region = {P | P ∈ cell A.K ∧ P.2.2 = p}) :
    vertices l.polygon = (A.model S C).baseCorners p := by
  have e := base_hull S C l hp hl
  apply ext_eq e
  intro P hP
  have h : P ∈ l.polygon := by rw [e]; exact subset_convexHull _ _ hP
  rcases hP with ⟨j,rfl⟩|⟨j,rfl⟩
  · exact mark_corner S C j (.inl rfl) hp l h
  · exact mark_corner S C j (.inr rfl) hp l h

theorem strip_hull (j : A.Edge) (hj : 0 < (A.K j).shift) :
    let M := A.model S C
    (Face.strip (A := A) j hj).polygon =
      convexHull ℝ {M.mark j 0 0,M.mark j 0 1,M.mark j 1 0,M.mark j 1 1} := by
  let M := A.model S C
  let V : Set Point := {M.mark j 0 0,M.mark j 0 1,M.mark j 1 0,M.mark j 1 1}
  change _ = convexHull ℝ V
  have hc : ∀ u p, u ∈ UnitRange → p ∈ UnitRange →
      M.mark j u p ∈ (Face.strip (A := A) j hj).polygon := by
    intro u p hu hp
    exact ⟨M.A.edge j u p,M.A.edge_on M.F j hu hp,rfl⟩
  apply Subset.antisymm
  · intro R h
    obtain ⟨P,hp,rfl⟩ := h
    have hs : OnSide M.K j P.1 P.2.1 P.2.2 := hp
    obtain ⟨s,h1,h2⟩ := M.on_edge j hs
    have hx : M.physical P = M.mark j s P.2.2 := congrArg M.physical h2
    change M.physical P ∈ convexHull ℝ V
    rw [hx.trans (M.bilinear j s P.2.2)]
    have hh := convex_convexHull ℝ V
    have ha : M.mark j 0 0 ∈ convexHull ℝ V := subset_convexHull _ V (by simp [V])
    have hb : M.mark j 0 1 ∈ convexHull ℝ V := subset_convexHull _ V (by simp [V])
    have hd : M.mark j 1 0 ∈ convexHull ℝ V := subset_convexHull _ V (by simp [V])
    have he : M.mark j 1 1 ∈ convexHull ℝ V := subset_convexHull _ V (by simp [V])
    exact mix_in hh (mix_in hh ha hb hs.1.1) (mix_in hh hd he hs.1.1) h1
  · apply convexHull_min _ (Face.convex _)
    intro R hr
    have h0 : (0:ℝ) ∈ UnitRange := ⟨le_rfl,zero_le_one⟩
    have h1 : (1:ℝ) ∈ UnitRange := ⟨zero_le_one,le_rfl⟩
    simp only [V,mem_insert_iff,mem_singleton_iff] at hr
    rcases hr with rfl|rfl|rfl|rfl
    · exact hc _ _ h0 h0
    · exact hc _ _ h0 h1
    · exact hc _ _ h1 h0
    · exact hc _ _ h1 h1

include S C in
theorem trapezoid (j : A.Edge) (hj : 0 < (A.K j).shift) :
    SparseSides.Trapezoid (Face.strip (A := A) j hj).polygon := by
  let M := A.model S C
  let l := Face.strip (A := A) j hj
  let V : Set Point := {M.mark j 0 0,M.mark j 0 1,M.mark j 1 0,M.mark j 1 1}
  have e : l.polygon = convexHull ℝ V := strip_hull S C j hj
  refine ⟨l.planar,l.spans S,M.mark j 0 0,M.mark j 1 0,
    M.mark j 0 1,M.mark j 1 1,?_,?_,?_,e,?_⟩
  · exact fun h => zero_ne_one (M.mark_injective j ⟨le_rfl,zero_le_one⟩ h)
  · exact fun h => zero_ne_one (M.mark_injective j ⟨zero_le_one,le_rfl⟩ h)
  · intro u v eq
    have eq := (M.mark_linear j u 0).trans (eq.trans (M.mark_linear j v 1).symm)
    exact zero_ne_one (show (0:ℝ) = 1 from congrArg (fun p : Point => p.2.2) (M.physical_inj eq))
  apply ext_eq e
  intro P hP
  have h : P ∈ l.polygon := by rw [e]; exact subset_convexHull _ _ hP
  simp only [V,mem_insert_iff,mem_singleton_iff] at hP
  rcases hP with rfl|rfl|rfl|rfl
  · exact mark_corner S C j (.inl rfl) (.inl rfl) l h
  · exact mark_corner S C j (.inl rfl) (.inr rfl) l h
  · exact mark_corner S C j (.inr rfl) (.inl rfl) l h
  · exact mark_corner S C j (.inr rfl) (.inr rfl) l h

theorem Face.sharp (l : A.Face) (S : Panel.Sized A.K μ t) :
    Convex ℝ l.polygon ∧ PlanarFace l.polygon ∧ HasTriangle l.polygon ∧
    (vertices l.polygon).Finite ∧ l.polygon = convexHull ℝ (vertices l.polygon) := by
  refine ⟨l.convex,l.planar,l.spans S,?_⟩
  let C := A.F.corners
  cases l with
  | front =>
    have hp : (0:ℝ) = 0 ∨ (0:ℝ) = 1 := .inl rfl
    rw [base_vertices S C _ hp rfl]
    exact ⟨(A.model S C).baseCorners_finite 0,base_hull S C _ hp rfl⟩
  | back =>
    have hp : (1:ℝ) = 0 ∨ (1:ℝ) = 1 := .inr rfl
    rw [base_vertices S C _ hp rfl]
    exact ⟨(A.model S C).baseCorners_finite 1,base_hull S C _ hp rfl⟩
  | strip j hj =>
    obtain ⟨_,_,a,b,c,d,_,_,_,h,e⟩ := trapezoid S C j hj
    unfold vertices
    rw [e]
    exact ⟨by simp,h⟩

set_option maxHeartbeats 500000 in
theorem base_count (hp : p ∈ UnitRange)
    (hl : ∀ i, C.left i = i-1) (hr : ∀ i, C.right i = i+1) :
    ((A.model S C).baseCorners p).ncard = A.n+1 := by
  let M := A.model S C
  let f (i : A.Edge) := M.mark i 0 p
  have h0 : (0:ℝ) ∈ UnitRange := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ) ∈ UnitRange := ⟨zero_le_one,le_rfl⟩
  have he : M.baseCorners p = range f := by
    change range f ∪ range (fun j : A.Edge => M.mark j 1 p) = range f
    apply Subset.antisymm _ (fun _ h => Or.inl h)
    rintro _ (⟨j,rfl⟩|⟨j,rfl⟩)
    · exact ⟨j,rfl⟩
    refine ⟨j+1,congrArg M.physical ?_⟩
    exact (C.edge_contacts A.F (i := j+1) (j := j) h0 h1 hp).mpr
      (.inr ⟨.inl ⟨by rw [hl,add_sub_cancel_right],rfl⟩,.inr ⟨(hr _).symm,rfl⟩⟩)
  have hi : Function.Injective f := by
    intro i j e
    rcases (C.edge_contacts A.F (i := i) (j := j) h0 h0 hp).mp (M.physical_inj e)
      with h|⟨a,b⟩
    · exact h.1
    have h := (a.resolve_right (fun hc => zero_ne_one hc.2)).1
    have k := (b.resolve_right (fun hc => zero_ne_one hc.2)).1
    rw [hl] at k
    exact False.elim (C.distinct i (h.symm.trans (by rw [hr,k,sub_add_cancel])))
  rw [show (A.model S C).baseCorners p = range f from he,ncard_range_of_injective hi]
  simp [Edge]

end Plate

namespace Blueprint.Good
variable (g : R.Good μ η δ)
def degree (i : ι) : (g.plate i).Face → ℕ
  | .front | .back => (g.plate i).n+1
  | .strip _ _ => 4

theorem degree_eq (i : ι) (l : (g.plate i).Face) :
    (vertices l.polygon).ncard = g.degree i l := by
  have h0 : (0:ℝ) ∈ UnitRange := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ) ∈ UnitRange := ⟨zero_le_one,le_rfl⟩
  cases l with
  | front =>
    rw [Plate.base_vertices (g.sized i) (g.corners i) _ (p := 0) (.inl rfl) rfl]
    exact Plate.base_count _ _ h0 (fun _ => rfl) (fun _ => rfl)
  | back =>
    rw [Plate.base_vertices (g.sized i) (g.corners i) _ (p := 1) (.inr rfl) rfl]
    exact Plate.base_count _ _ h1 (fun _ => rfl) (fun _ => rfl)
  | strip j hj => exact SparseSides.four (Plate.trapezoid (g.sized i) (g.corners i) j hj)

end Blueprint.Good

#print axioms Blueprint.Good.degree_eq
#print axioms Plate.Face.sharp
#print axioms Plate.trapezoid
end SaddleShell.DividerMotion
