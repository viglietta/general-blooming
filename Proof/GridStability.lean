import GridRobust

noncomputable section
namespace SaddleMount.TrianglePair.Approx.Grid
open ExplicitNormal EffectivePlane TriangleTree.Deform

theorem inner_bound {x y : R} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    |inner x y| ≤ 3*a*b := by
  have ha := (norm_nonneg _).trans hx
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] at hx hy
  have u {v w : ℝ} (p : |v| ≤ a) (q : |w| ≤ b) : |v*w| ≤ a*b := by
    rw [abs_mul]
    exact mul_le_mul p q (abs_nonneg _) ha
  unfold inner
  apply (abs_add_le _ _).trans
  exact (add_le_add ((abs_add_le _ _).trans (add_le_add (u hx.1 hy.1)
    (u hx.2.1 hy.2.1))) (u hx.2.2 hy.2.2)).trans (le_of_eq (by ring))

theorem cross_bound {x y : R} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    ‖crossR x y‖ ≤ 2*a*b := by
  have ha := (norm_nonneg _).trans hx
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] at hx hy ⊢
  have u {v w : ℝ} (p : |v| ≤ a) (q : |w| ≤ b) : |v*w| ≤ a*b := by
    rw [abs_mul]
    exact mul_le_mul p q (abs_nonneg _) ha
  have t {r s : ℝ} (p : |r| ≤ a*b) (q : |s| ≤ a*b) : |r-s| ≤ 2*a*b :=
    (abs_sub _ _).trans ((add_le_add p q).trans (le_of_eq (by ring)))
  exact ⟨t (u hx.2.1 hy.2.2) (u hx.2.2 hy.2.1),
    t (u hx.2.2 hy.1) (u hx.1 hy.2.2),t (u hx.1 hy.2.1) (u hx.2.1 hy.1)⟩

theorem triple_bound {x y z : R} {a b c : ℝ}
    (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) (hz : ‖z‖ ≤ c) :
    |triple x y z| ≤ 6*a*b*c :=
  (inner_bound hx (cross_bound hy hz)).trans (le_of_eq (by ring))

theorem triple_diff {a b c x y z : R} {s δ : ℝ}
    (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ s) (hy : ‖y‖ ≤ s) (hz : ‖z‖ ≤ s)
    (u : ‖a-x‖ ≤ δ) (v : ‖b-y‖ ≤ δ) (w : ‖c-z‖ ≤ δ) :
    |triple a b c - triple x y z| ≤ 18*δ*s^2 := by
  have eq : triple a b c - triple x y z =
      triple (a-x) y z + triple (b-y) z a + triple (c-z) a b := by
    simp [triple,inner,crossR]
    ring
  rw [eq]
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add (triple_bound u hy hz) (triple_bound v hz ha)))
      (triple_bound w ha hb)).trans (le_of_eq (by ring)))

variable {α : Type} {a b : α → R} {M δ : ℝ}

theorem four_eq (a : α → R) (i : Four α) :
    Four.test a i = triple (a i.2.1-a i.1) (a i.2.2.1-a i.1) (a i.2.2.2-a i.1) := by
  simp only [Four.test,orient,SaddleShell.volume,triple,crossR,inner]
  ring

theorem four_error (ha : ∀ i, ‖a i‖ ≤ M) (hb : ∀ i, ‖b i‖ ≤ M)
    (h : ∀ i, dist (a i) (b i) ≤ δ) (i : Four α) :
    |Four.test a i - Four.test b i| ≤ 144*δ*M^2 := by
  have side {f : α → R} (hf : ∀ i, ‖f i‖ ≤ M) (x y : α) : ‖f x-f y‖ ≤ 2*M :=
    (norm_sub_le _ _).trans ((add_le_add (hf x) (hf y)).trans (le_of_eq (by ring)))
  have shift (x y : α) : ‖(a x-a y)-(b x-b y)‖ ≤ 2*δ := by
    rw [show (a x-a y)-(b x-b y) = (a x-b x)-(a y-b y) by abel]
    apply (norm_sub_le _ _).trans
    rw [← dist_eq_norm,← dist_eq_norm,two_mul]
    exact add_le_add (h x) (h y)
  rw [four_eq,four_eq]
  exact (triple_diff (side ha _ _) (side ha _ _) (side hb _ _) (side hb _ _)
    (shift _ _) (shift _ _) (shift _ _)).trans (le_of_eq (by ring))

def stableBits (B p : ℕ) := 3*p + 2*(B+2) + 9

theorem stable_limit (B p : ℕ) :
    144 * step (stableBits B p) * ((2:ℝ)^(B+2))^2 < step (3*p)/2 := by
  rw [stableBits,step,step,←pow_mul,mul_comm (B+2),pow_add,pow_add]
  field_simp
  norm_num

variable {B p e : ℕ} {f : α → R} {q : α → V}

theorem Robust.volume_error (g : Robust e B p f q)
    (h : ∀ i, dist (a i) (lift (q i)) ≤ step (stableBits B p)) (i : Four α) :
    |Four.test a i - Four.test (lift ∘ q) i| < step (3*p)/2 := by
  have bound (i : α) : ‖a i‖ ≤ (2:ℝ)^(B+2) := by
    have r := norm_sub_le (a i - lift (q i)) (-lift (q i))
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg,←dist_eq_norm] at r
    rw [pow_succ (2:ℝ) (B+1)]
    linarith only [r,h i,g.size i,step_small (stableBits B p),
      one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=B+1)]
  have ref (i : α) : ‖(lift ∘ q) i‖ ≤ (2:ℝ)^(B+2) :=
    (g.size i).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  exact (four_error bound ref h i).trans_lt (stable_limit B p)

theorem Robust.sign (g : Robust e B p f q)
    (h : ∀ i, dist (a i) (lift (q i)) ≤ step (stableBits B p))
    {i : Four α} (d : Four.distinct i) :
    0 < Four.test a i * Four.test (lift ∘ q) i ∧
      step (3*p+1) ≤ |Four.test a i| := by
  have u := abs_lt.mp (g.volume_error h i)
  have z : step (3*p) ≤ |Four.test (lift ∘ q) i| := g.clear i d
  have t := step_pos (3*p)
  have s : step (3*p+1) = step (3*p)/2 := by rw [step,step,pow_succ]; ring
  rw [s]
  rcases le_or_gt 0 (Four.test (lift ∘ q) i) with he|he
  · rw [abs_of_nonneg he] at z
    have l : 0 < Four.test a i := by linarith only [u,z,t]
    rw [abs_of_pos l]
    exact ⟨mul_pos l (t.trans_le z),by linarith only [u,z]⟩
  · rw [abs_of_neg he] at z
    have l : Four.test a i < 0 := by linarith only [u,z,t]
    rw [abs_of_neg l]
    exact ⟨mul_pos_of_neg_of_neg l he,by linarith only [u,z]⟩

theorem Robust.general (g : Robust e B p f q)
    (h : ∀ i, dist (a i) (lift (q i)) ≤ step (stableBits B p)) :
    General a := fun _i d => abs_pos.mp ((step_pos _).trans_le (g.sign h d).2)


theorem four_dilation (a : α → R) (t : ℝ) (i : Four α) :
    Four.test (fun j => t • a j) i = t^3 * Four.test a i := by
  rw [four_eq,four_eq,← smul_sub,← smul_sub,← smul_sub,triple_scale]
  ring

theorem Robust.sign_dilated (g : Robust e B p f q)
    (h : ∀ i, dist (a i) (lift (q i)) ≤ step (stableBits B p))
    {t : ℝ} (ht : 0 < t) {i : Four α} (d : Four.distinct i) :
    0 < Four.test (fun j => t • a j) i * Four.test (lift ∘ q) i ∧
      t^3 * step (3*p+1) ≤ |Four.test (fun j => t • a j) i| := by
  rw [four_dilation,mul_assoc,abs_mul,abs_of_pos (pow_pos ht 3)]
  exact ⟨mul_pos (pow_pos ht 3) (g.sign h d).1,
    mul_le_mul_of_nonneg_left (g.sign h d).2 (pow_pos ht 3).le⟩

theorem Robust.general_dilated (g : Robust e B p f q)
    (h : ∀ i, dist (a i) (lift (q i)) ≤ step (stableBits B p))
    {t : ℝ} (ht : 0 < t) : General (fun i => t • a i) := by
  intro i d
  rw [four_dilation]
  exact mul_ne_zero (pow_pos ht _).ne' (g.general h i d)

theorem nonflat {x : α → R} (g : General x) {i j k l : α} (d : Four.distinct (i,j,k,l))
    {n : R} (hn : n ≠ 0) (h₁ : inner n (x j - x i) = 0) (h₂ : inner n (x k - x i) = 0) :
    inner n (x l - x i) ≠ 0 := by
  intro h₃
  have nz := g _ d
  rw [four_eq] at nz
  have u := solve nz n
  simp only [h₁,h₂,h₃,zero_smul,zero_add,smul_zero] at u
  exact hn u.symm

theorem max_error {x y : R} {δ : ℝ} (hδ : 0 ≤ δ) (h : err x y ≤ δ^2) :
    dist x y ≤ δ :=
  le_of_sq_le_sq ((error_dist x y).trans h) hδ

theorem Robust.integer_nonflat (g : Robust e B p f q) {x : α → V}
    (h : ∀ i, err (lift (x i)) (lift (q i)) ≤ step (stableBits B p)^2)
    {D : ℕ} (hD : 0 < D) : General (fun i => lift ((D:ℚ) • x i)) := by
  have t : (fun i => lift ((D:ℚ) • x i)) = (fun i => (D:ℝ) • lift (x i)) := by
    funext i
    ext <;> simp [lift]
  rw [t]
  exact g.general_dilated (fun i => max_error (step_pos _).le (h i)) (by positivity)

#print axioms four_error
#print axioms Robust.sign
#print axioms Robust.general
#print axioms Robust.sign_dilated
#print axioms nonflat
#print axioms Robust.integer_nonflat

end SaddleMount.TrianglePair.Approx.Grid
end
