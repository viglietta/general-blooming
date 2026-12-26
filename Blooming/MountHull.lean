import CoreExtent
import Mathlib.Analysis.Convex.Hull

noncomputable section
namespace SaddleMount

theorem Band.dist_convex (I : Band) (D x y : ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    I.dist D (a*x+b*y) ≤ a*I.dist D x + b*I.dist D y := by
  have bounds (t : ℝ) : D*I.lo-t ≤ I.dist D t ∧ t-D*I.hi ≤ I.dist D t :=
    ⟨(le_max_left _ _).trans (le_max_right _ _),(le_max_right _ _).trans (le_max_right _ _)⟩
  apply max_le (add_nonneg (mul_nonneg ha (I.nonneg _ _)) (mul_nonneg hb (I.nonneg _ _)))
  apply max_le
  · linarith only [mul_le_mul_of_nonneg_left (bounds x).1 ha,
      mul_le_mul_of_nonneg_left (bounds y).1 hb,congrArg (· * (D*I.lo)) hab]
  · linarith only [mul_le_mul_of_nonneg_left (bounds x).2 ha,
      mul_le_mul_of_nonneg_left (bounds y).2 hb,congrArg (· * (D*I.hi)) hab]

namespace Pair
variable {p : Pair} {r a b : ℝ}

theorem Design.penalty_convex (D : p.Design r) (I : Band) (x y k : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    p.penalty I (a*x+b*y-k) ≤ a*p.penalty I (x-k) + b*p.penalty I (y-k) := by
  rw [show a*x+b*y-k = a*(x-k)+b*(y-k) by linarith [congrArg (· * k) hab]]
  unfold Pair.penalty
  split
  · linarith only [mul_le_mul_of_nonneg_left
      (I.dist_convex p.D (x-k) (y-k) ha hb hab) D.scales.Lpos.le,
      congrArg (· * p.g) hab]
  · linarith only [congrArg (· * p.g) hab]

theorem Design.lower_convex (D : p.Design r) (x y : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    p.lower (a*x+b*y) ≤ a*p.lower x + b*p.lower y := by
  unfold lower
  linarith only [D.penalty_convex p.B x y p.j ha hb hab,congrArg (· * (p.h-p.l*p.j)) hab]

theorem Design.upper_concave (D : p.Design r) (x y : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    a*p.upper x + b*p.upper y ≤ p.upper (a*x+b*y) := by
  unfold upper
  linarith only [D.penalty_convex p.A x y p.i ha hb hab,congrArg (· * (p.h+p.k*p.i)) hab]

def leftBounds (p : Pair) (r : ℝ) : Set (ℝ × ℝ) :=
  {v | |p.x v.1 v.2| ≤ 6/r ∧ p.lower v.1 ≤ v.2 ∧
    0 ≤ p.depthL r v.1 v.2 ∧ p.depthL r v.1 v.2 ≤ 2/r^3}

def rightBounds (p : Pair) (r : ℝ) : Set (ℝ × ℝ) :=
  {v | |p.v v.1 v.2| ≤ 6/r ∧ v.1 ≤ 1/r ∧ v.2 ≤ p.upper v.1 ∧
    0 ≤ p.depthR r v.1 v.2 ∧ p.depthR r v.1 v.2 ≤ 2/r^3}

theorem blend_le {x y k : ℝ} (hx : x ≤ k) (hy : y ≤ k)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) : a*x+b*y ≤ k :=
  (add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)).trans_eq
    (by rw [← add_mul,hab,one_mul])

theorem blend_abs {x y k : ℝ} (hx : |x| ≤ k) (hy : |y| ≤ k)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) : |a*x+b*y| ≤ k := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  exact blend_le hx hy ha hb hab

theorem Design.convex_leftBounds (D : p.Design r) : Convex ℝ (p.leftBounds r) := by
  rintro ⟨y,z⟩ ⟨x₁,h₁,l₁,u₁⟩ ⟨t,w⟩ ⟨x₂,h₂,l₂,u₂⟩ a b ha hb hab
  change |p.x (a*y+b*t) (a*z+b*w)| ≤ _ ∧ p.lower (a*y+b*t) ≤ a*z+b*w ∧
    0 ≤ p.depthL r (a*y+b*t) (a*z+b*w) ∧ p.depthL r (a*y+b*t) (a*z+b*w) ≤ _
  have ex : p.x (a*y+b*t) (a*z+b*w) = a*p.x y z+b*p.x t w := by
    unfold x; linarith only [congrArg (· * p.i) hab]
  have ed : p.depthL r (a*y+b*t) (a*z+b*w) = a*p.depthL r y z+b*p.depthL r t w := by
    unfold depthL; rw [ex]; linarith only [congrArg (· * (1/r^3)) hab]
  rw [ex,ed]
  exact ⟨blend_abs x₁ x₂ ha hb hab,(D.lower_convex y t ha hb hab).trans
    (add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)),
    add_nonneg (mul_nonneg ha l₁) (mul_nonneg hb l₂),blend_le u₁ u₂ ha hb hab⟩

theorem Design.convex_rightBounds (D : p.Design r) : Convex ℝ (p.rightBounds r) := by
  rintro ⟨y,z⟩ ⟨x₁,k₁,h₁,l₁,u₁⟩ ⟨t,w⟩ ⟨x₂,k₂,h₂,l₂,u₂⟩ a b ha hb hab
  change |p.v (a*y+b*t) (a*z+b*w)| ≤ _ ∧ a*y+b*t ≤ _ ∧ a*z+b*w ≤ p.upper (a*y+b*t) ∧
    0 ≤ p.depthR r (a*y+b*t) (a*z+b*w) ∧ p.depthR r (a*y+b*t) (a*z+b*w) ≤ _
  have ev : p.v (a*y+b*t) (a*z+b*w) = a*p.v y z+b*p.v t w := by
    unfold v; linarith only [congrArg (· * p.j) hab]
  have ed : p.depthR r (a*y+b*t) (a*z+b*w) = a*p.depthR r y z+b*p.depthR r t w := by
    unfold depthR; rw [ev]; linarith only [congrArg (· * (1/r^3)) hab]
  rw [ev,ed]
  exact ⟨blend_abs x₁ x₂ ha hb hab,blend_le k₁ k₂ ha hb hab,
    (add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)).trans
    (D.upper_concave y t ha hb hab),add_nonneg (mul_nonneg ha l₁) (mul_nonneg hb l₂),
    blend_le u₁ u₂ ha hb hab⟩

theorem Design.hull_extent (D : p.Design r) {L R : Set (ℝ × ℝ)}
    (hl : L ⊆ p.leftBounds r) (hr : R ⊆ p.rightBounds r)
    {y z u w : ℝ} (l : (y,z) ∈ convexHull ℝ L) (g : (u,w) ∈ convexHull ℝ R) :
    p.Extents r y z u w ∧ 0 ≤ p.depthL r y z ∧ p.depthL r y z ≤ 2/r^3 ∧
    0 ≤ p.depthR r u w ∧ p.depthR r u w ≤ 2/r^3 := by
  obtain ⟨x,h,lq,lq'⟩ := convexHull_min hl D.convex_leftBounds l
  obtain ⟨v,ub,k,rq,rq'⟩ := convexHull_min hr D.convex_rightBounds g
  exact ⟨⟨x,v,ub,h,k⟩,lq,lq',rq,rq'⟩

theorem Design.core_left (D : p.Design r) {y z : ℝ}
    (hy : |y| ≤ 1/r) (hz : z ≤ r^6) (hl : p.lower y ≤ z) :
    (y,z) ∈ p.leftBounds r := by
  have h := D.pos
  have more : (1:ℝ)/r ≤ 7/r := by gcongr; norm_num
  have z' : |z| ≤ r^6 := by
    unfold lower at hl
    refine abs_le.mpr ⟨?_,hz⟩
    linarith only [hl,abs_le.mp D.h,
      abs_le.mp (D.tangent D.l D.j (hy.trans more)),
      D.penalty p.B (y-p.j),D.drop 18 6,D.drop 44 6,pow_pos h 6]
  obtain ⟨lx,lq,lq'⟩ := D.side D.i D.α D.k hy z' (x := p.x y z) rfl (d := p.x y z-y) rfl
  exact ⟨lx,hl,lq,lq'⟩

theorem Design.core_right (D : p.Design r) {u w : ℝ}
    (hu : |u| ≤ 1/r) (hw : -(r^6) ≤ w) (hr : w ≤ p.upper u) :
    (u,w) ∈ p.rightBounds r := by
  have h := D.pos
  have more : (1:ℝ)/r ≤ 7/r := by gcongr; norm_num
  have w' : |w| ≤ r^6 := by
    unfold upper at hr
    refine abs_le.mpr ⟨hw,?_⟩
    linarith only [hr,abs_le.mp D.h,
      abs_le.mp (D.tangent D.k D.i (hu.trans more)),
      D.penalty p.A (u-p.i),D.drop 18 6,D.drop 44 6,pow_pos h 6]
  obtain ⟨rv,rq,rq'⟩ := D.side D.j D.β (k := -p.l) (by rw [abs_neg]; exact D.l)
    hu w' (x := p.v u w) (by unfold v; ring) (abs_sub_comm u (p.v u w))
  exact ⟨rv,(abs_le.mp hu).2,hr,rq,rq'⟩

#print axioms SaddleMount.Pair.Design.hull_extent

end Pair
end SaddleMount
