import PolygonRational
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace SaddlePolygon.Boundary
open SaddlePolygon

def turn (a b c : Point) := (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)

theorem cycle (a b c : Point) : turn a b c = turn b c a := by unfold turn; ring
theorem flip (a b c : Point) : turn a b c = -turn a c b := by unfold turn; ring
@[simp] theorem turn1 (a b : Point) : turn a b a = 0 := by simp [turn]
@[simp] theorem turn2 (a b : Point) : turn a b b = 0 := by unfold turn; ring
@[simp] theorem turn3 (a b : Point) : turn a a b = 0 := by simp [turn]

theorem turn_mix {s t : ℝ} (h : s+t=1) (a b c d : Point) :
    turn a b (s • c + t • d) = s*turn a b c + t*turn a b d := by
  simp only [turn,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linarith only [congrArg (· * (a.1*b.2-a.2*b.1)) h]

structure Outline (K : Set Point) where
  verts : Finset Point
  hull : convexHull ℝ (verts : Set Point) = K
  full : (interior K).Nonempty
  needed : ∀ p ∈ verts, p ∉ convexHull ℝ ((verts : Set Point) \ {p})

variable {K : Set Point}

theorem extract {g : Finset Point} (hull : convexHull ℝ (g : Set Point) = K)
    (full : (interior K).Nonempty) : ∃ P : Outline K, P.verts ⊆ g := by
  classical
  let S := g.powerset.filter fun t : Finset Point => convexHull ℝ (t : Set Point) = K
  have hg : g ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl g),hull⟩
  obtain ⟨s,hs,mn⟩ := Finset.exists_min_image S Finset.card ⟨g,hg⟩
  obtain ⟨sg,eq⟩ := Finset.mem_filter.mp hs
  have sub := Finset.mem_powerset.mp sg
  refine ⟨⟨s,eq,full,?_⟩,sub⟩
  intro p hp bad
  have small : convexHull ℝ ((s.erase p : Finset Point) : Set Point) = K := by
    rw [← eq,Finset.coe_erase]
    apply Set.Subset.antisymm (convexHull_mono Set.sdiff_subset)
    apply convexHull_min _ (convex_convexHull _ _)
    intro x hx
    by_cases e : x = p
    · exact e.symm ▸ bad
    exact subset_convexHull ℝ _ ⟨hx,e⟩
  have he : s.erase p ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans sub),small⟩
  exact (not_lt_of_ge (mn _ he)) (Finset.card_erase_lt_of_mem hp)

namespace Outline

variable (P : Outline K) {a b c d : Point}

theorem off_line (hne : a ≠ b) : ∃ x ∈ P.verts, turn a b x ≠ 0 := by
  by_contra! bad
  have sub : K ⊆ {x | turn a b x = 0} := by
    rw [← P.hull]
    apply convexHull_min (show (P.verts : Set Point) ⊆ {x | turn a b x = 0} from fun _ hx => bad _ hx)
    intro x hx y hy s t _ _ h
    change turn a b x = 0 at hx
    change turn a b y = 0 at hy
    change turn a b (s • x + t • y) = 0
    rw [turn_mix h,hx,hy]; ring
  obtain ⟨x,hx⟩ := P.full
  obtain ⟨ε,he,ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have base : turn a b x = 0 := sub (interior_subset hx)
  have x₁ : turn a b (x.1+ε/2,x.2) = 0 := by
    apply sub; apply ball
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,dist_self,Real.dist_eq,
      add_sub_cancel_left,abs_of_pos (half_pos he)]
    exact ⟨by linarith,he⟩
  have x₂ : turn a b (x.1,x.2+ε/2) = 0 := by
    apply sub; apply ball
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,dist_self,Real.dist_eq,
      add_sub_cancel_left,abs_of_pos (half_pos he)]
    exact ⟨he,by linarith⟩
  unfold turn at base x₁ x₂
  exact hne (Prod.ext (mul_left_cancel₀ he.ne' (by linarith))
    (mul_left_cancel₀ he.ne' (by linarith)))

theorem other (a : Point) : ∃ x ∈ P.verts, x ≠ a := by
  have h : a ≠ (a.1+1,a.2) := fun e => by linarith [congrArg Prod.fst e]
  obtain ⟨x,hx,e⟩ := P.off_line h
  exact ⟨x,hx,by rintro rfl; simp at e⟩

theorem no_mix (ha : a ∈ P.verts) (hb : b ∈ P.verts) (hc : c ∈ P.verts)
    (ab : a ≠ b) (ac : a ≠ c)
    {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1)
    (x : a.1 = (1-t)*b.1+t*c.1) (y : a.2 = (1-t)*b.2+t*c.2) : False := by
  apply P.needed a ha
  have eq : a = (1-t) • b + t • c := Prod.ext x y
  exact eq.symm ▸ ((convex_convexHull ℝ ((P.verts : Set Point) \ {a}))
    (subset_convexHull ℝ _ ⟨hb,ab.symm⟩) (subset_convexHull ℝ _ ⟨hc,ac.symm⟩)
    (sub_nonneg.mpr hi) lo (by ring))

theorem general (ha : a ∈ P.verts) (hb : b ∈ P.verts) (hc : c ∈ P.verts)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : turn a b c ≠ 0 := by
  intro eq
  unfold turn at eq
  have param : ∃ t : ℝ, c.1 = (1-t)*a.1+t*b.1 ∧ c.2 = (1-t)*a.2+t*b.2 := by
    by_cases h : b.1 = a.1
    · have u : b.2-a.2 ≠ 0 := sub_ne_zero.mpr (fun e => ab (Prod.ext h.symm e.symm))
      refine ⟨(c.2-a.2)/(b.2-a.2),?_,?_⟩
      · field_simp; rw [h] at eq ⊢; linarith
      · field_simp; ring
    · have u := sub_ne_zero.mpr h
      refine ⟨(c.1-a.1)/(b.1-a.1),?_,?_⟩
      · field_simp; ring
      · field_simp; linarith
  obtain ⟨t,x,y⟩ := param
  by_cases h : t < 0
  · have p := sub_pos.mpr (show t < 1 by linarith)
    refine P.no_mix ha hc hb ac ab (t := -t/(1-t))
      (div_nonneg (neg_nonneg.mpr h.le) p.le) ((div_le_one p).mpr (by linarith)) ?_ ?_
    · field_simp; linarith
    · field_simp; linarith
  by_cases u : t ≤ 1
  · exact P.no_mix hc ha hb ac.symm bc.symm (le_of_not_gt h) u x y
  · have p : 0 < t := by linarith
    refine P.no_mix hb ha hc ab.symm bc (t := 1/t) (by positivity)
      ((div_le_one p).mpr (by linarith)) ?_ ?_
    · field_simp; linarith
    · field_simp; linarith

end Outline

theorem triangle {a b c p : Point} {K : Set Point} (cv : Convex ℝ K)
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (h : 0 < turn a b c)
    (h1 : 0 ≤ turn b c p) (h2 : 0 ≤ turn c a p) (h3 : 0 ≤ turn a b p) : p ∈ K := by
  let u := turn b c p / turn a b c
  let v := turn c a p / turn a b c
  let w := turn a b p / turn a b c
  obtain ⟨x,hx,hx'⟩ := cv.exists_mem_add_smul_eq ha hb
    (show 0 ≤ u from div_nonneg h1 h.le) (show 0 ≤ v from div_nonneg h2 h.le)
  have sum : u+v+w=1 := by unfold u v w; field_simp; unfold turn; ring
  have p' := cv hx hc (show 0 ≤ u+v by unfold u v; positivity)
    (show 0 ≤ w from div_nonneg h3 h.le) sum
  rw [hx'] at p'
  have e : u • a + v • b + w • c = p := by
    ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,u,v,w] <;>
      field_simp <;> unfold turn <;> ring
  exact e ▸ p'

namespace Outline
variable (P : Outline K) {a b c d : Point}

theorem trans (ha : a ∈ P.verts) (hb : b ∈ P.verts) (hc : c ∈ P.verts)
    (hd : d ∈ P.verts) (u : 0 < turn a b c) (v : 0 < turn a c d) :
    0 < turn a b d := by
  have ab : a ≠ b := by rintro rfl; simp at u
  have ac : a ≠ c := by rintro rfl; simp at u
  have ad : a ≠ d := by rintro rfl; simp at v
  have bd : b ≠ d := by rintro rfl; rw [flip] at v; linarith
  rcases (P.general ha hb hd ab ad bd).lt_or_gt with bad | h
  · exfalso
    apply P.needed a ha
    let S := (P.verts : Set Point) \ {a}
    apply triangle (a:=b) (b:=c) (c:=d) (convex_convexHull ℝ S)
      (subset_convexHull ℝ S ⟨hb,ab.symm⟩) (subset_convexHull ℝ S ⟨hc,ac.symm⟩)
      (subset_convexHull ℝ S ⟨hd,ad.symm⟩)
    all_goals unfold turn at u v bad ⊢; linarith only [u,v,bad]
  · exact h

#print axioms SaddlePolygon.Boundary.extract
#print axioms SaddlePolygon.Boundary.Outline.trans

end Outline
end SaddlePolygon.Boundary
