import ApproxStart

noncomputable section
namespace SaddleMount.TrianglePair.Approx.Quant
open ExplicitNormal EffectivePlane

theorem step_down {i j : ℕ} (h : i ≤ j) : step j ≤ step i := by
  unfold step
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem step2_down {i j : ℕ} (h : i ≤ j) : step j ^ 2 ≤ step i ^ 2 :=
  pow_le_pow_left₀ (step_pos j).le (step_down h) _

theorem step_split (i j : ℕ) : step (i+j) = step i * step j := by
  simp only [step,pow_add,one_div,mul_inv]

theorem flip (x y : R) : err x y = err y x := by
  simp [err,len,inner]
  ring

theorem cauchy_sq (x y : R) : inner x y ^ 2 ≤ len x * len y := by
  have a := nonneg (crossR x y)
  have c : inner y x = inner x y := by simp only [inner]; ring
  change 0 ≤ inner _ _ at a
  rw [Initial.lagrange,c] at a
  change 0 ≤ len x * len y - inner x y * inner x y at a
  linarith only [a]

theorem diff_err (x y a b : R) : err (x-y) (a-b) ≤ 2 * (err x a + err y b) := by
  have h := nonneg ((x-a)+(y-b))
  simp [err,len,inner] at h ⊢
  linarith only [h]

theorem relative_bound {k d : ℕ} {v w : R}
    (h : err v w ≤ 4 * step (k+d+6)^2) (sep : step d^2 ≤ len w) :
    0 < len v ∧ err v w ≤ step (k+4)^2 * len v := by
  have small : err v w ≤ step d ^ 2 / 1024 := by
    have a := h.trans (mul_le_mul_of_nonneg_left (step2_down (show d+6 ≤ k+d+6 by omega))
      (by norm_num : (0:ℝ) ≤ 4))
    rw [step_split d 6,show step 6 = 1/64 by norm_num [step]] at a
    linarith only [a]
  have e := triangle w v 0
  have ev : err v 0 = len v := by simp only [err,sub_zero]
  have ew : err w 0 = len w := by simp only [err,sub_zero]
  rw [ev,ew,flip w v] at e
  have s : step d ^ 2 ≤ 4 * len v := by linarith only [small,sep,e,sq_nonneg (step d)]
  constructor
  · linarith only [s,sq_pos_of_pos (step_pos d)]
  calc
    err v w ≤ 4 * step (k+d+6)^2 := h
    _ = step (k+4)^2 * (step d^2 / 4) := by
      rw [show k+d+6 = k+4+d+2 by omega,step_split (k+4+d) 2,step_split (k+4) d,
        show step 2 = 1/4 by norm_num [step]]
      ring
    _ ≤ step (k+4)^2 * len v :=
      mul_le_mul_of_nonneg_left (by linarith only [s]) (sq_nonneg _)

theorem seam {k d : ℕ} {p q : V} {P Q : R}
    (hp : err (lift p) P ≤ step (k+d+6)^2)
    (hq : err (lift q) Q ≤ step (k+d+6)^2)
    (sep : step d^2 ≤ len (Q-P)) :
    q - p ≠ 0 ∧ err (lift (q-p)) (Q-P) ≤ step (k+4)^2 * len (lift (q-p)) := by
  have h : err (lift (q-p)) (Q-P) ≤ 4 * step (k+d+6)^2 := by
    rw [lift_sub]
    linarith only [hp,hq,diff_err (lift q) (lift p) Q P]
  have r := relative_bound h sep
  refine ⟨fun e => ?_,r.2⟩
  have a := r.1
  simp [e,lift,len,inner] at a

theorem approximate_normal {k d : ℕ} {p q n z : V} {P Q u : R}
    (hs : Seed p q n) (hu : len u = 1) (hv : inner (Q-P) u = 0)
    (hp : err (lift p) P ≤ step (k+d+6)^2)
    (hq : err (lift q) Q ≤ step (k+d+6)^2)
    (sep : step d^2 ≤ len (Q-P))
    (hz : err (lift z) u ≤ 3 * step (k+4)^2) :
    err (lift (pencil n p q z).1) u ≤ step k ^ 2 := by
  obtain ⟨ne,h⟩ := seam hp hq sep
  have g := guard_bits k
  have v := transmitted_error hs.1 ne (by rw [dot_sub,hs.2,sub_self])
    hu hv h hz (by linarith only [g.1])
  change err (lift (transmit n (q-p) z)) u ≤ _
  linarith only [v.2.2,g.2]

theorem anchor_residual {k m : ℕ} {p n : V} {P X u : R}
    (hn : dot n n = 1) (orth : inner (P-X) u = 0)
    (span : len (X-P) ≤ (2:ℝ)^(2*m))
    (hp : err (lift p) P ≤ step (k+m+1)^2)
    (ne : err (lift n) u ≤ step (k+m+1)^2) :
    (residual (n,dot p n) X)^2 ≤ step k^2 := by
  let a := inner (P-lift p) (lift n)
  let b := inner (X-P) (lift n-u)
  have eq : residual (n,dot p n) X = a + b := by
    change inner X (lift n) - (dot p n : ℝ) = _
    rw [← lift_dot]
    simp [a,b,inner] at orth ⊢
    linarith only [orth]
  have ha : a^2 ≤ step (k+m+1)^2 := by
    have v : len (lift n) = 1 := by rw [lift_len,hn,Rat.cast_one]
    have t := cauchy_sq (P-lift p) (lift n)
    rw [v,mul_one] at t
    exact t.trans ((flip P (lift p)).le.trans hp)
  have hb : b^2 ≤ (2:ℝ)^(2*m) * step (k+m+1)^2 :=
    (cauchy_sq (X-P) (lift n-u)).trans
      (mul_le_mul span ne (nonneg _) (by positivity))
  have x : (2:ℝ)^(2*m) * step (k+m+1)^2 = step k^2 / 4 := by
    rw [step_split (k+m) 1,step_split k m,show step 1 = 1/2 by norm_num [step],
      Nat.mul_comm 2 m,pow_mul]
    unfold step
    field_simp
    ring
  have y := ha.trans (step2_down (show k+1 ≤ k+m+1 by omega))
  rw [step_split k 1,show step 1 = 1/2 by norm_num [step]] at y
  rw [eq]
  linarith only [x,hb,y,sq_nonneg (a-b)]

def edgeBits (k d m : ℕ) := k+m+1+d+6

theorem choose_pencil {k d m : ℕ} {p q n : V} {P Q X u : R}
    (hs : Seed p q n) (hu : len u = 1)
    (ha : inner (P-X) u = 0) (hb : inner (Q-X) u = 0)
    (hp : err (lift p) P ≤ step (edgeBits k d m)^2)
    (hq : err (lift q) Q ≤ step (edgeBits k d m)^2)
    (sep : step d^2 ≤ len (Q-P)) (span : len (X-P) ≤ (2:ℝ)^(2*m)) :
    ∃ z : V, Bound (k+m+5) z ∧
      err (lift (pencil n p q z).1) u ≤ step k^2 ∧ (residual (pencil n p q z) X)^2 ≤ step k^2 := by
  obtain ⟨z,hz,e⟩ := approximate hu (k+m+1+4)
  have orth : inner (Q-P) u = 0 := by
    simp [inner] at ha hb ⊢
    linarith only [ha,hb]
  have t := approximate_normal (k:=k+m+1) (d:=d) hs hu orth hp hq sep e
  refine ⟨z,hz,t.trans (step2_down (by omega)),?_⟩
  exact anchor_residual (seed_plane hs z).1 ha span
    (hp.trans (step2_down (show k+m+1 ≤ edgeBits k d m by unfold edgeBits; omega))) t

#print axioms choose_pencil
end SaddleMount.TrianglePair.Approx.Quant
end
