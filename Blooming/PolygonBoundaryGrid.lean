import PolygonBoundaryOutput
import PolygonBoundaryLabels

noncomputable section
namespace SaddlePolygon.Boundary

def GridPoint (D : ℝ) (p : Point) : Prop :=
  (∃ x : ℤ, D*p.1 = x) ∧ (∃ y : ℤ, D*p.2 = y)

theorem grid_turn {D : ℝ} {p q r : Point}
    (a : GridPoint D p) (b : GridPoint D q) (c : GridPoint D r)
    (h : 0 < turn p q r) (pos : 0 < D) : 1 ≤ D^2 * turn p q r := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := a
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := b
  obtain ⟨⟨s,hs⟩,⟨t,ht⟩⟩ := c
  let z := (u-x)*(t-y)-(v-y)*(s-x)
  have e : D^2 * turn p q r = z := by
    unfold z turn
    push_cast
    rw [← hx,← hy,← hu,← hv,← hs,← ht]
    ring
  have h' : 0 < (z:ℝ) := e ▸ mul_pos (pow_pos pos 2) h
  have hp : 0 < z := by exact_mod_cast h'
  have hp' : 1 ≤ z := hp
  rw [e]
  exact_mod_cast hp'

theorem grid {I : Type} [Fintype I] {g : I → Point} (q : ∀ i, RatPt (g i)) :
    ∃ D : ℕ, 0 < D ∧ D = ∏ i, ((q i).1.choose.den * (q i).2.choose.den) ∧
      ∀ i, GridPoint D (g i) := by
  classical
  let a (i : I) := (q i).1.choose
  let b (i : I) := (q i).2.choose
  let D := ∏ i, ((a i).den * (b i).den)
  have pos : 0 < D := Finset.prod_pos (fun i _ => Nat.mul_pos (a i).den_pos (b i).den_pos)
  have scale (x : ℚ) (hx : x.den ∣ D) : ∃ z : ℤ, (D:ℝ)*(x:ℝ) = z := by
    obtain ⟨m,hm⟩ := hx
    have ne : (x.den : ℝ) ≠ 0 := by exact_mod_cast x.den_ne_zero
    refine ⟨m*x.num,?_⟩
    rw [hm,Rat.cast_def x]
    push_cast
    field_simp
  refine ⟨D,pos,rfl,fun i => ?_⟩
  have dv : (a i).den*(b i).den ∣ D :=
    Finset.dvd_prod_of_mem (fun j => (a j).den*(b j).den) (Finset.mem_univ i)
  constructor
  · rw [← (q i).1.choose_spec]
    exact scale (a i) ((dvd_mul_right _ _).trans dv)
  · rw [← (q i).2.choose_spec]
    exact scale (b i) ((dvd_mul_left _ _).trans dv)

namespace Outline
variable {K : Set Point} (P : Outline K)

theorem length_bound {B : ℝ} (hB : 1 ≤ B) (bound : ∀ i : P.Vertex,
    |i.val.1| ≤ B ∧ |i.val.2| ≤ B) (i : P.Vertex) : P.len i ≤ 4*B := by
  have bound' {x y : ℝ} (a : |x| ≤ B) (b : |y| ≤ B) : (x-y)^2 ≤ (2*B)^2 := by
    rw [sq_le_sq,abs_of_nonneg (by linarith : 0 ≤ 2*B),abs_le]
    constructor <;> linarith [abs_le.mp a,abs_le.mp b]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by linarith,?_⟩
  linarith only [bound' (bound (P.next i)).1 (bound i).1,bound' (bound (P.next i)).2 (bound i).2,
      sq_nonneg B]

theorem grid_margin {D B μ : ℝ} (pos : 0 < D) (hB : 1 ≤ B)
    (bound : ∀ i : P.Vertex, |i.val.1| ≤ B ∧ |i.val.2| ≤ B)
    (grid : ∀ i : P.Vertex, GridPoint D i.val)
    (small : μ ∈ Set.Ioo (0:ℝ) (1/100))
    (size : μ ≤ 1/(16*B^2*D^2)) : P.Margin μ := by
  have d := pow_pos pos 2
  have gap (i j k : P.Vertex) (h : 0 < turn i.val j.val k.val) :
      μ*(4*B*(4*B)) ≤ turn i.val j.val k.val := by
    have m := (le_div_iff₀ (by positivity : 0 < 16*B^2*D^2)).mp size
    apply le_of_mul_le_mul_left _ d
    linarith only [m,grid_turn (grid i) (grid j) (grid k) h pos]
  refine ⟨small,?_,?_⟩
  · intro i
    rw [P.det_formula,le_div_iff₀ (mul_pos (P.len_pos _) (P.len_pos _))]
    have z : i ≠ P.next (P.next i) := by simpa using P.distinct (P.next i)
    apply le_trans _ (gap _ _ _ ((P.edge_next i).support _ z (P.edge_next _).diff))
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (P.length_bound hB bound _) (P.length_bound hB bound _)
        (P.len_pos _).le (by linarith)) small.1.le
  · intro i k ik pk
    rw [P.slack_formula,le_div_iff₀ (P.len_pos k)]
    have nk : P.next k ≠ i := fun eq => pk (by rw [← eq,P.prev_next])
    apply le_trans _ (gap _ _ _ ((P.edge_next k).support _ ik.symm nk))
    exact mul_le_mul_of_nonneg_left ((P.length_bound hB bound k).trans
      (le_mul_of_one_le_right (by linarith) (by linarith))) small.1.le

#print axioms SaddlePolygon.Boundary.grid
#print axioms SaddlePolygon.Boundary.Outline.grid_margin

end Outline
end SaddlePolygon.Boundary
