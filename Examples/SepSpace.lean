import SepHull

noncomputable section
namespace SmallLock
open SaddleShell Set

set_option maxHeartbeats 600000

theorem Form.plane {A : Set Point} (f : Form) (norm : 0 < f.a^2 + f.b^2 + f.c^2)
    (h : ∀ x ∈ A, f.eval x = 0) (x : Point) (hx : x ∈ A) : PlanarFace (convexHull ℝ A) := by
  have zero : ∀ y ∈ convexHull ℝ A, f.eval y = 0 := by
    intro y hy
    exact le_antisymm (f.negative (fun z hz => (h z hz).le) _ hy)
      (f.support (B := A) (fun z hz => ⟨(h z hz).ge, fun _ => hz⟩) _ hy).1
  let E : Placement := ⟨id, continuous_id, fun _ _ => rfl, fun _ _ _ => rfl⟩
  refine E.bisector (d := -f.d) norm x (eq_neg_of_add_eq_zero_left (h x hx)) ?_
  intro y hy
  exact ⟨y, rfl, eq_neg_of_add_eq_zero_left (zero y hy)⟩

theorem Base.Good.triangle {x y z : Point} (h : Base.Good x y z) {A : Set Point}
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) : HasTriangle A := by
  refine ⟨x, hx, y, hy, z, hz, ?_, ?_⟩
  · intro eq
    subst y
    have e : sqDist x x = 0 := by simp [sqDist]
    rw [Base.Good, e, mul_zero, zero_mul] at h
    exact (sq_nonneg _).not_gt h
  intro s eq
  subst z
  have e₁ : sqDist (mix3 x y s) x = s^2 * sqDist y x := by
    simp only [mix3, sqDist]
    ring
  have e₂ : sqDist y (mix3 x y s) = (1-s)^2 * sqDist y x := by
    simp only [mix3, sqDist]
    ring
  rw [Base.Good, e₁, e₂] at h
  exact (show 4 * sqDist y x * (s^2 * sqDist y x) =
      (sqDist y x + s^2 * sqDist y x - (1-s)^2 * sqDist y x)^2 by ring).le.not_gt h

theorem cramer_zero {a b c u v w p q r l m n : ℝ}
    (h₁ : a*u + b*v + c*w = 0) (h₂ : a*p + b*q + c*r = 0)
    (h₃ : a*l + b*m + c*n = 0)
    (hv : u*(q*n-r*m) - v*(p*n-r*l) + w*(p*m-q*l) ≠ 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have cancel (t : ℝ) (h : (u*(q*n-r*m) - v*(p*n-r*l) + w*(p*m-q*l))*t = 0) : t = 0 :=
    (mul_eq_zero.mp h).resolve_left hv
  refine ⟨cancel a ?_, cancel b ?_, cancel c ?_⟩
  · linear_combination (q*n-r*m)*h₁ + (w*m-v*n)*h₂ + (v*r-w*q)*h₃
  · linear_combination (r*l-p*n)*h₁ + (u*n-w*l)*h₂ + (w*p-u*r)*h₃
  · linear_combination (p*m-q*l)*h₁ + (v*l-u*m)*h₂ + (u*q-v*p)*h₃

theorem nonplanar4 {A : Set Point} {x y z w : Point}
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) (hw : w ∈ A)
    (vol : volume4 x y z w ≠ 0) : ¬ PlanarFace A := by
  rintro ⟨P, Q, ne, eq⟩
  have h (s : Point) (hs : s ∈ A) :
      (P.1-Q.1)*(s.1-x.1) + (P.2.1-Q.2.1)*(s.2.1-x.2.1) + (P.2.2-Q.2.2)*(s.2.2-x.2.2) = 0 := by
    have ex := eq x hx
    have es := eq s hs
    unfold sqDist at ex es
    linarith
  obtain ⟨a, b, c⟩ := cramer_zero (h y hy) (h z hz) (h w hw) vol
  exact ne (Prod.ext (sub_eq_zero.mp a) (Prod.ext (sub_eq_zero.mp b) (sub_eq_zero.mp c)))

end SmallLock
end
