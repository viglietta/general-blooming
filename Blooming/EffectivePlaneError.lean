import EffectivePlane

noncomputable section
namespace SaddleMount.EffectivePlane
open ExplicitNormal

abbrev R := ℝ × ℝ × ℝ
def lift (x : V) : R := (x.1,x.2.1,x.2.2)
def inner (x y : R) := x.1*y.1 + x.2.1*y.2.1 + x.2.2*y.2.2
def len (x : R) := inner x x
def err (x y : R) := len (x-y)

theorem lift_dot (x y : V) : inner (lift x) (lift y) = (dot x y : ℝ) := by
  simp [lift,inner,dot]

theorem lift_len (x : V) : len (lift x) = (dot x x : ℝ) := lift_dot x x

theorem lift_err (x y : V) : err (lift x) (lift y) = (distSq x y : ℝ) := by
  simp [lift,inner,dot,err,len,distSq]

theorem nonneg (x : R) : 0 ≤ len x := by
  unfold len inner
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

theorem error_nonneg (x y : R) : 0 ≤ err x y := nonneg _

theorem decompose (x y : R) :
    len x = len y + 2*inner (x-y) y + err x y := by
  simp [len,inner,err]; ring

theorem triangle (x y u : R) : err x u ≤ 2*(err x y + err y u) := by
  have h := nonneg ((x-y)-(y-u))
  simp [err,len,inner] at h ⊢
  linarith only [h]

theorem cauchy {u : R} (hu : len u = 1) (z : R) : inner z u ^ 2 ≤ len z := by
  have eq : len (z - inner z u • u) =
      len z - 2 * inner z u ^ 2 + inner z u ^ 2 * len u := by
    simp [len,inner]; ring
  have t := nonneg (z - inner z u • u)
  rw [eq,hu] at t
  linarith only [t]

theorem norm_defect {x u : R} (hu : len u = 1) (e : err x u ≤ 1) :
    (1 - len x)^2 ≤ 10 * err x u := by
  have h : (inner (x-u) u)^2 ≤ err x u := cauchy hu _
  have sq : err x u ^ 2 ≤ err x u := by
    nlinarith only [mul_le_mul_of_nonneg_left e (error_nonneg x u)]
  rw [decompose x u,hu]
  linarith only [h,sq,sq_nonneg (2 * inner (x-u) u - err x u)]

variable {n v x : V} {u : R} {ε : ℝ}

theorem snapped (hn : dot n n = 1) (hu : len u = 1)
    (h : err (lift x) u ≤ ε) (he : ε ≤ 1) :
    err (lift (snap n x)) u ≤ 22*ε := by
  have a : err (lift (snap n x)) (lift x) ≤ (1-len (lift x))^2 := by
    rw [lift_err,lift_len]
    exact_mod_cast snap_dist hn x
  have b := a.trans (norm_defect hu (h.trans he))
  linarith only [b,h,triangle (lift (snap n x)) (lift x) u]

theorem free_error (hu : len u = 1) (h : err (lift x) u ≤ ε) (he : ε ≤ 1) :
    dot (free x) (free x) = 1 ∧ err (lift (free x)) u ≤ 22*ε :=
  ⟨free_unit _,snapped (by norm_num [dot]) hu h he⟩

theorem project_formula (hv : v ≠ 0) (x : V) (u : R) :
    len (lift v) * err (lift (project v x)) u =
      len (lift v) * err (lift x) u +
        (inner (lift v) u)^2 - (inner (lift v) (lift x-u))^2 := by
  have nz : len (lift v) ≠ 0 := by
    rw [lift_len]
    exact_mod_cast (positive hv).ne'
  have form : lift (project v x) =
      lift x - (inner (lift v) (lift x) / len (lift v)) • lift v := by
    rw [lift_dot,lift_len,dot_comm v x]
    ext <;> simp [lift,project]
  have id (a b : R) (t : ℝ) :
      err (a - t • b) u =
        err a u - 2 * t * inner b (a-u) + t^2 * len b := by
    simp [len,inner,err]; ring
  have sub : inner (lift v) (lift x-u) = inner (lift v) (lift x) - inner (lift v) u := by
    simp [inner]; ring
  rw [form,id,sub]
  field_simp
  ring

theorem project_error (hv : v ≠ 0) (x : V)
    {v₀ : R} (hu : len u = 1) (hp : inner v₀ u = 0)
    {δ : ℝ} (h : err (lift v) v₀ ≤ δ * len (lift v)) :
    err (lift (project v x)) u ≤ err (lift x) u + δ := by
  have c : inner (lift v) u ^ 2 ≤ err (lift v) v₀ := by
    have eq : inner (lift v - v₀) u = inner (lift v) u - inner v₀ u := by
      simp [inner]; ring
    have t := cauchy hu (lift v-v₀)
    rwa [eq,hp,sub_zero] at t
  have pos : 0 < len (lift v) := by
    rw [lift_len]
    exact_mod_cast positive hv
  apply le_of_mul_le_mul_left _ pos
  rw [project_formula hv]
  linarith only [h,c,sq_nonneg (inner (lift v) (lift x-u))]

theorem transmitted_error (hn : dot n n = 1) (hv : v ≠ 0) (hp : dot v n = 0)
    {v₀ : R} (hu : len u = 1) (huv : inner v₀ u = 0)
    {δ : ℝ} (h : err (lift v) v₀ ≤ δ * len (lift v))
    (hx : err (lift x) u ≤ ε) (small : ε + δ ≤ 1) :
    dot (transmit n v x) (transmit n v x) = 1 ∧ dot v (transmit n v x) = 0 ∧
      err (lift (transmit n v x)) u ≤ 22*(ε+δ) := by
  have t := transmitted hn hv hp x
  exact ⟨t.1,t.2,snapped hn hu ((project_error hv x hu huv h).trans
    (add_le_add_left hx δ)) small⟩

#print axioms transmitted_error
#print axioms free_error
end SaddleMount.EffectivePlane
