import GateNeighborhood

noncomputable section
namespace SurfaceExact.Polygon
open SaddleShell SaddleShell.Crease SaddleShell.ActualFaces FiniteDrawing
open ContinuousBlooming.Drawings.Integer.Gate
open scoped Classical
open Set Relation
set_option maxHeartbeats 1100000
set_option maxRecDepth 5500


open Filter Topology
variable {α : Type} [Fintype α] {D : Data α} {i : α} {a w : Point}

namespace Cells
variable (H : Cells D)
include H

theorem support_nearby (hw : w ∈ polygon D i) (only : single D w i)
    (ha : a ∈ corners D i) :
    ∀ᶠ y in 𝓝 w, PlanarFace (insert y (polygon D i)) →
      ∀ z : Point, (∀ q ∈ corners D i, dot3 z a ≤ dot3 z q) → dot3 z a ≤ dot3 z y := by
  obtain ⟨j,hj,k,hk,ne⟩ := Finset.one_lt_card.mp
    (show 1 < (star D i a).card by rw [H.closed.twice i a ha]; decide)
  obtain ⟨e,l⟩ := (Finset.mem_filter.mp hj).2
  obtain ⟨f,r⟩ := (Finset.mem_filter.mp hk).2
  have m : a ∈ common D i j := Finset.mem_inter.mpr ⟨ha,l⟩
  have n : a ∈ common D i k := Finset.mem_inter.mpr ⟨ha,r⟩
  obtain ⟨b,hb,ab,t,s⟩ := H.other e m
  obtain ⟨c,hc,ac,g,v⟩ := H.other f n
  have bc : b ≠ c := by
    rintro rfl
    exact ne (H.closed.pairs _ _ _ e f (s.trans v.symm))
  have ma := H.corner ha
  have mb := H.corner (Finset.mem_inter.mp hb).1
  have mc := H.corner (Finset.mem_inter.mp hc).1
  have off : w ∉ edge a b := by
    rw [← edge_of_two (H.meet i j e.1) ab ma mb
      (H.corner (Finset.mem_inter.mp m).2).1 (H.corner (Finset.mem_inter.mp hb).2).1]
    exact fun u => e.1 (only j u.2).symm
  have off' : w ∉ edge a c := by
    rw [← edge_of_two (H.meet i k f.1) ac ma mc
      (H.corner (Finset.mem_inter.mp n).2).1 (H.corner (Finset.mem_inter.mp hc).2).1]
    exact fun u => f.1 (only k u.2).symm
  have cv : Convex ℝ (polygon D i) := convex_convexHull .. 
  filter_upwards [positive_weight (H.cell i).1 cv ma mb mc ab ac bc hw t off,
    positive_weight (H.cell i).1 cv ma mc mb ac ab bc.symm hw g off'] with y l₁ l₂
  intro hp z minimal
  obtain ⟨u,v,h⟩ := plane_coords hp ma mb mc ab ac bc
  have pv := l₁ _ _ h
  have pu := l₂ _ _ (h.trans (add_comm _ _))
  have eq : dot3 z y - dot3 z a = u*(dot3 z b-dot3 z a)+v*(dot3 z c-dot3 z a) := by
    rw [show y = u • (b-a) + v • (c-a) + a from sub_eq_iff_eq_add.mp h]
    simp [dot3]
    ring
  apply sub_nonneg.mp
  rw [eq]
  exact add_nonneg
    (mul_nonneg pu.le (sub_nonneg.mpr (minimal b (Finset.mem_inter.mp hb).1)))
    (mul_nonneg pv.le (sub_nonneg.mpr (minimal c (Finset.mem_inter.mp hc).1)))

theorem inside_of_single (hw : w ∈ polygon D i) (only : single D w i) :
    Inside (polygon D i) w := by
  have ev : ∀ᶠ y in 𝓝 w, ∀ a ∈ corners D i, PlanarFace (insert y (polygon D i)) →
      ∀ z : Point, (∀ q ∈ corners D i, dot3 z a ≤ dot3 z q) → dot3 z a ≤ dot3 z y :=
    (eventually_all_finset _).mpr fun _ ha => H.support_nearby hw only ha
  obtain ⟨ε,p,e⟩ := Metric.eventually_nhds_iff.mp ev
  refine ⟨ε,p,?_⟩
  intro y hy hp
  by_contra out
  obtain ⟨z,d,h,k⟩ := Separation.separate ((D i).finite_toSet.image Prod.fst) out
  have ne : (corners D i).Nonempty := by
    by_contra g
    have emp : Prod.fst '' (↑(D i) : Set (Point × Point)) = (∅ : Set Point) := by
      change points D false i = ∅
      rw [←corner_set,Finset.not_nonempty_iff_eq_empty.mp g]
      exact Finset.coe_empty
    rw [polygon,emp,convexHull_empty] at hw
    contradiction
  obtain ⟨a,ha,m⟩ := Finset.exists_min_image (corners D i) (dot3 z) ne
  have u := e hy a ha hp z m
  have a' : a ∈ points D false i := by rwa [← corner_set]
  have t := h a a'
  simp only [Separation.eval,dot3] at u k t
  linarith

omit H in
theorem extend {S : Set Point} (pl : PlanarFace S) (hw : w ∈ S)
    (inside : Inside S w) (ha : a ∈ S) :
    ∃ y ∈ S, ∃ u ∈ Ioo (0:ℝ) 1, mix3 a y u = w := by
  obtain ⟨ε,he,ball⟩ := inside
  have ct : Continuous (fun x : ℝ => mix3 w a (-x)) := by unfold mix3; fun_prop
  obtain ⟨δ,hd,k⟩ := Metric.continuousAt_iff.mp (ct.continuousAt (x := 0)) ε he
  let r := δ/2
  have pos : 0 < r := by unfold r; positivity
  have lt : Dist.dist r 0 < δ := by rw [Real.dist_eq,sub_zero,abs_of_pos pos]; unfold r; linarith
  have close : Dist.dist (mix3 w a (-r)) w < ε := by simpa [mix3] using k lt
  have plane : PlanarFace (insert (mix3 w a (-r)) S) := by
    obtain ⟨P,Q,pq,coords⟩ := pl
    refine ⟨P,Q,pq,?_⟩
    rintro z (rfl|m)
    · have x := coords w hw
      have y := coords a ha
      simp only [mix3,sqDist] at x y ⊢
      linear_combination (1+r)*x - r*y
    exact coords _ m
  have pd : 0 < 1+r := by linarith
  refine ⟨_,ball _ close plane,1/(1+r),⟨by positivity,(div_lt_one pd).mpr (by linarith)⟩,?_⟩
  ext <;> simp only [mix3] <;> field_simp <;> ring

theorem single_iff_inside (hw : w ∈ polygon D i) :
    single D w i ↔ Inside (polygon D i) w := by
  refine ⟨H.inside_of_single hw,?_⟩
  intro inside j hj
  by_contra ne
  have bad := (H.meet i j (Ne.symm ne)).1
  apply bad.1.2
  intro a ha
  obtain ⟨y,hy,u,hu,e⟩ := extend (H.cell i).1 hw inside ha
  exact (bad.2.2 _ ha _ hy _ hu (by rw [e]; exact ⟨hw,hj⟩)).1

end Cells
end SurfaceExact.Polygon
