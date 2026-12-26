import SolverSampleShellPlacement

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

variable {m : Slot ι} {B : Option ι}

theorem travel_sq (I : Side) (P : Point) (t u : ℝ) :
    sqDist (pose I t (1-u) P) (placed t P) =
      P.2.2^2 * ((gain I.shift t (1-u))^2+(t*u)^2) := by
  simp only [pose,push,sqDist,placed]
  linear_combination (P.2.2 * gain I.shift t (1-u))^2 * I.unit

theorem travel_le (a : 0 < I.shift) (w : 0 < t) (x : P.2.2 ∈ Set.Icc (0:ℝ) 1)
    {u : ℝ} (v : u ∈ Set.Icc (0:ℝ) 1) :
    sqDist (pose I t (1-u) P) (placed t P) ≤ ((t^2/I.shift+t)*u)^2 := by
  have z : 1-u ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr v.2,sub_le_self _ v.1⟩
  have h := gain_nonneg a t z
  have r : gain I.shift t (1-u) ≤ t^2/I.shift * u := by
    rw [div_mul_eq_mul_div,le_div_iff₀ a]
    simpa using gain_bound I.shift t z
  have b := v.1
  rw [travel_sq]
  apply le_trans (mul_le_of_le_one_left (by positivity) (pow_le_one₀ x.1 x.2))
  rw [add_mul]
  linarith only [pow_le_pow_left₀ h r 2,mul_nonneg (h.trans r) (mul_nonneg w.le b)]

def price (L : ι → Side) (t : ℝ) : Slot ι → ℝ
  | none => t
  | some (b,i) => t^2/(wall b (L i)).shift + t

theorem Part.price_pos (p : Part L B μ P m) (h : 0 < μ) (w : 0 < t) :
    0 < price L t m := by
  rcases m with _|⟨b,i⟩
  · exact w
  exact add_pos (div_pos (sq_pos_of_pos w) (p.pos h)) w

theorem Part.speed (p : Part L B μ P m) (h : 0 < μ) (E : Placement) (w : 0 < t)
    {u : ℝ} (v : u ∈ Set.Icc (0:ℝ) 1) :
    dist ((motion E L t m u).f (E.f (placed t P))) (E.f (placed t P)) ≤ price L t m * u := by
  rw [p.rotate h E t v]
  apply le_of_sq_le_sq _ (mul_nonneg (p.price_pos h w).le v.1)
  refine (sq_lower _ _).trans ?_
  rw [E.rigid]
  rcases m with _|⟨b,i⟩
  · simpa [trace,sqDist] using (sq_nonneg (price L t (none : Slot ι) * u))
  rw [← cross_dist b t,trace,swing_face,cross_place]
  exact travel_le (p.pos h) w (cross_cell b p.cell).1 v

#print axioms Part.speed
#print axioms Part.price_pos
end TriangleTree.Book.Jacket
