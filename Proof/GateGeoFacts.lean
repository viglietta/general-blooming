import GateSurface
noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate
open Complexity FiniteDrawing SaddleShell SaddleShell.DividerMotion SaddleShell.ActualFaces
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 410000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096

open Set
variable {α : Type} {D : Data α} {p q : Point × Point} {i : α}

def joined (D : Data α) (i : α) := convexHull ℝ (↑(D i) : Set (Point × Point))

theorem first_image (D : Data α) (i : α) : Prod.fst '' joined D i = polygon D i :=
  (LinearMap.fst ℝ Point Point).image_convexHull _

theorem last_image (D : Data α) (i : α) : Prod.snd '' joined D i = sheet D true i :=
  (LinearMap.snd ℝ Point Point).image_convexHull _

namespace Surface
variable (h : Surface D)
include h

theorem extended (hp : p ∈ joined D i) (hq : q ∈ joined D i) :
    sqDist p.1 q.1 = sqDist p.2 q.2 := by
  let good (x y : Point × Point) := sqDist x.1 y.1 = sqDist x.2 y.2
  let test (x : Point × Point) := ∀ z ∈ D i, good x z
  let S := {x | ∀ y, test y → good y x}
  have sub : (↑(D i) : Set (Point × Point)) ⊆ S := fun x m y e => e _ m
  have grow (x : Point × Point) (a : x ∈ S) : test x := by
    intro z v
    have r := a z (h.rigid i z v)
    rw [show good x z ↔ good z x by unfold good;rw [Corner.symmetry x.1,Corner.symmetry x.2]]
    exact r
  have cv : Convex ℝ S := by
    intro x hx y hy a b _ _ e z r
    change sqDist z.1 (a • x.1+b • y.1) = sqDist z.2 (a • x.2+b • y.2)
    rw [variance _ _ _ e,variance _ _ _ e,show sqDist z.1 x.1 = sqDist z.2 x.2 from hx _ r,
      show sqDist z.1 y.1 = sqDist z.2 y.2 from hy _ r,
      show sqDist x.1 y.1 = sqDist x.2 y.2 from hy _ (grow _ hx)]
  exact convexHull_min sub cv hq _ (grow _ (convexHull_min sub cv hp))

theorem matched (hp : p ∈ joined D i) (hq : q ∈ joined D i) : p.1 = q.1 ↔ p.2 = q.2 := by
  have e := h.extended hp hq
  constructor
  · intro d
    apply FiniteDrawing.equal
    rw [←e,d];simp [sqDist]
  intro d
  apply FiniteDrawing.equal
  rw [e,d];simp [sqDist]

theorem realize (i : α) : ∃ f : Point → Point,
    IsRigid (polygon D i) f ∧ f '' polygon D i = sheet D true i ∧
    (∀ v ∈ D i, f v.1 = v.2) ∧
    (∀ x ∈ polygon D i, ∀ y ∈ polygon D i, ∀ t ∈ UnitRange,
      f (mix3 x y t) = mix3 (f x) (f y) t) := by
  have lift : ∀ x : Point, ∃ y : Point, x ∈ polygon D i → (x,y) ∈ joined D i := by
    intro x
    by_cases e : x ∈ polygon D i
    · rw [←first_image] at e
      obtain ⟨⟨p,q⟩,m,rfl⟩ := e
      exact ⟨q,fun _ => m⟩
    exact ⟨0,fun a => (e a).elim⟩
  choose f g using lift
  have rigid : IsRigid (polygon D i) f := fun p a q b =>
    (h.extended (g _ a) (g _ b)).symm
  have e (v : Point × Point) (m : v ∈ joined D i) : f v.1 = v.2 :=
    (h.matched (g _ ((first_image D i) ▸ (show v.1 ∈ Prod.fst '' joined D i from ⟨v,m,rfl⟩))) m).mp rfl
  refine ⟨f,rigid,?_,fun v a => e v (subset_convexHull ℝ _ a),?_⟩
  · rw [←last_image]
    exact Subset.antisymm (by rintro _ ⟨x,a,rfl⟩;exact ⟨_,g _ a,rfl⟩) (by
      rintro _ ⟨v,m,rfl⟩; exact ⟨v.1,by rw [←first_image];exact ⟨v,m,rfl⟩,e v m⟩)
  intro x a y b t l
  exact weighted rigid a b (sub_add_cancel 1 t)
    (mix_in (convex_convexHull ℝ _) a b l)

theorem projected (i : α) {p : Point} (m : p ∈ points D true i) :
    IsCorner (sheet D true i) p := by
  obtain ⟨v,hv,rfl⟩ := m
  change IsCorner _ v.2
  have e := h.extreme i v.1 ⟨v,hv,rfl⟩
  have w : v ∈ joined D i := subset_convexHull ℝ _ hv
  rw [←last_image]
  refine ⟨⟨_,w,rfl⟩,?_⟩
  rintro _ ⟨x,a,rfl⟩ _ ⟨y,b,rfl⟩ t l q
  have z : (1-t) • x + t • y ∈ joined D i :=
    convex_convexHull ℝ _ a b (sub_pos.mpr l.2).le l.1.le (sub_add_cancel 1 t)
  have d : mix3 x.1 y.1 t = v.1 := (h.matched z w).mpr q
  have k := e.2 x.1 (by rw [←first_image];exact ⟨_,a,rfl⟩) y.1
    (by rw [←first_image];exact ⟨_,b,rfl⟩) t l d
  exact ⟨(h.matched a w).mp k.1,(h.matched b w).mp k.2⟩

theorem contact (b : Bool) (i j : α) :
    sheet D b i ∩ sheet D b j = convexHull ℝ (points D b i ∩ points D b j) := by
  by_cases n : i = j
  · subst j
    simp [sheet]
  apply Subset.antisymm _ (subset_inter (convexHull_mono inter_subset_left)
    (convexHull_mono inter_subset_right))
  cases b
  · exact folded_cover (h.exactJoint _ _ n)
  exact h.developed i j n

#print axioms realize
#print axioms projected
#print axioms contact
end Surface
end ContinuousBlooming.Drawings.Integer.Gate
end
