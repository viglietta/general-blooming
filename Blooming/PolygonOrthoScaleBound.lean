import PolygonOrthoScaleArea

noncomputable section
namespace SaddlePolygon.Ortho
open Boundary
variable {K : Set Point} {B D μ : ℝ}

def Bounded (P : Outline K) (B : ℝ) := ∀ j : P.Vertex, |j.val.1| ≤ B ∧ |j.val.2| ≤ B

theorem length (P : Outline K) {C : Chart} {h : Point → ℝ} (metric : GraphMetric C h)
    (b : 1 ≤ B) (bounds : Bounded P B)
    (z : ∀ i j : P.Vertex, |h i.val - h j.val| ≤ 4*B)
    (i : (C.convert P).Vertex) : (C.convert P).len i ≤ 5*B := by
  have aux {x y : ℝ} (a : |x| ≤ B) (d : |y| ≤ B) : (x-y)^2 ≤ (2*B)^2 := by
    rw [sq_le_sq,abs_of_nonneg (by linarith : 0 ≤ 2*B),abs_le]
    constructor <;> linarith [abs_le.mp a,abs_le.mp d]
  have key (p q : (C.convert P).Vertex) : d2 p.val q.val ≤ (5*B)^2 := by
    obtain ⟨u,rfl⟩ := C.onto P p
    obtain ⟨v,rfl⟩ := C.onto P q
    change d2 (C.f u.val) (C.f v.val) ≤ _
    rw [metric,d2]
    have ht : (h u.val-h v.val)^2 ≤ (4*B)^2 := by
      rw [sq_le_sq,abs_of_nonneg (by linarith : 0 ≤ 4*B)]
      exact z u v
    linarith only [ht,aux (bounds u).1 (bounds v).1,aux (bounds u).2 (bounds v).2,sq_nonneg B]
  exact Real.sqrt_le_iff.mpr ⟨by linarith,key _ _⟩

theorem bound_margin (P : Outline K) {C : Chart} {h : Point → ℝ} (metric : GraphMetric C h)
    (b : 1 ≤ B) (bounds : Bounded P B)
    (z : ∀ i j : P.Vertex, |h i.val - h j.val| ≤ 4*B)
    (pos : 0 < D) (d : D ≤ B) (grid : ∀ i : P.Vertex, GridPoint D i.val)
    (small : μ ∈ Set.Ioo (0:ℝ) (1/100)) (size : μ ≤ 1/(128*B^4)) :
    (C.convert P).Margin μ := by
  let Q := C.convert P
  have gap (i j k : Q.Vertex) (u : 0 < turn i.val j.val k.val) :
      μ*(5*B*(5*B)) ≤ turn i.val j.val k.val := by
    have m := (le_div_iff₀ (by positivity : 0 < 128*B^4)).mp size
    apply le_of_mul_le_mul_left _ (pow_pos pos 2)
    calc
      _ ≤ B^2 * (μ*(5*B*(5*B))) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos.le d 2) (by have := small.1; positivity)
      _ ≤ 1 := by linarith only [m,show 0 < μ*B^4 by have := small.1; positivity]
      _ ≤ _ := to_grid metric P pos grid i j k u
  have len := length P metric b bounds z
  refine ⟨small,?_,?_⟩
  · intro i
    rw [Outline.det_formula,le_div_iff₀ (mul_pos (Q.len_pos _) (Q.len_pos _))]
    have e : i ≠ Q.next (Q.next i) := by simpa using Q.distinct (Q.next i)
    apply le_trans _ (gap _ _ _ ((Q.edge_next i).support _ e (Q.edge_next _).diff))
    exact mul_le_mul_of_nonneg_left (mul_le_mul (len i) (len _) (Q.len_pos _).le
      (by linarith)) small.1.le
  · intro i k ik pk
    rw [Outline.slack_formula,le_div_iff₀ (Q.len_pos k)]
    have nk : Q.next k ≠ i := fun e => pk (by rw [← e,Q.prev_next])
    apply le_trans _ (gap _ _ _ ((Q.edge_next k).support _ ik.symm nk))
    exact mul_le_mul_of_nonneg_left ((len k).trans
      (le_mul_of_one_le_right (by linarith) (by linarith))) small.1.le

#print axioms SaddlePolygon.Ortho.bound_margin
end SaddlePolygon.Ortho
