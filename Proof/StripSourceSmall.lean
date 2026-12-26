import StripSourceVerified

noncomputable section
namespace SaddleMount.Strip.Source
open FreeNet.Distributed.Twelve SaddleShell SaddleShell.DividerMotion Real

def rotationSize (k : ℕ) := π - included (crease k)

theorem sin_shallow {x : ℝ} (lo : 0 < x) (hi : x ≤ π/2) (s : sin x < 1/2) :
    x < 2*sin x := by
  have t : x ≤ 1 := by
    by_contra! h
    have g := sin_le_sin_of_le_of_le_pi_div_two (by linarith only [pi_pos] : -(π/2) ≤ 1) hi h.le
    have u := (abs_sub_le_iff.mp (sin_bound (x:=1) (by norm_num))).2
    norm_num at u
    linarith only [g,u,s]
  have f := (abs_sub_le_iff.mp (sin_bound (x:=x) (by rwa [abs_of_pos lo]))).2
  rw [abs_of_pos lo] at f
  have h3 : x^3 ≤ x := by grind [pow_le_of_le_one]
  have h5 : x^5 ≤ x := by grind [pow_le_of_le_one]
  linarith only [lo,f,h3,h5]

theorem turn_small {k : ℕ} (h : 2 ≤ k) :
    0 < rotationSize k ∧ 0 < sin (rotationSize k) ∧ sin (rotationSize k) < 2/(crease k:ℝ) ∧ rotationSize k < 4/(crease k:ℝ) := by
  have r : (0:ℝ) < crease k := by exact_mod_cast zero_lt_one.trans_le (crease_large k)
  have f := included_spec (crease_large k)
  have u : 0 < rotationSize k := sub_pos.mpr f.1.2
  have e : sin (rotationSize k) = 2*(crease k:ℝ)/((crease k:ℝ)^2+1) := by
    rw [rotationSize,sin_pi_sub,f.2.2.1]
  have s : sin (rotationSize k) < 2/(crease k:ℝ) := by
    rw [e,div_lt_div_iff₀ (by positivity) r]
    linarith
  have z : rotationSize k ≤ π/2 := by
    have p : 1 ≤ (crease k:ℝ)^2 := by exact_mod_cast crease_square k
    have v := arccos_le_arccos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr p)
      (show (0:ℝ) ≤ (crease k:ℝ)^2+1 by positivity))
    rw [arccos_zero] at v
    unfold rotationSize included
    linarith only [v]
  have b : 2/(crease k:ℝ) ≤ 1/2 := by
    rw [div_le_div_iff₀ r (by norm_num),crease]
    push_cast
    rw [one_mul,show (2:ℝ)*2=2^2 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine ⟨u,by rw [e]; positivity,s,?_⟩
  rw [show 4/(crease k:ℝ)=2*(2/(crease k:ℝ)) by ring]
  exact (sin_shallow u z (s.trans_le b)).trans (mul_lt_mul_of_pos_left s (by norm_num))

theorem turn_level (n j : ℕ) :
    let k := shellBits n j
    4/(crease k:ℝ) < levels (sourceRadius n) (boardWidth n) 0 / 4 := by
  intro k
  have q : 4+sourceBits n*45 < 2*k := by
    have b : 1 ≤ sourceBits n := by unfold sourceBits; omega
    unfold k shellBits
    omega
  have m := pow_lt_pow_right₀ (show (1:ℝ) < 2 by norm_num) q
  rw [pow_add,pow_mul] at m
  rw [levels,pow_zero,mul_one,sourceRadius,tolerance,crease,one_div,inv_pow,
    div_lt_div_iff₀ (by positivity) (by norm_num)]
  push_cast
  rw [←div_eq_inv_mul,lt_div_iff₀ (by positivity)]
  linarith only [m]

theorem turn_budget {n j b : ℕ} (h : 3*b ≤ 2*j) :
    4/(crease (shellBits n j):ℝ) < 1/(1000*((2:ℝ)^b)^3) := by
  have q : 12+b*3 < 2*shellBits n j := by unfold shellBits sourceBits; omega
  have m := pow_lt_pow_right₀ (show (1:ℝ)<2 by norm_num) q
  rw [pow_add,pow_mul] at m
  rw [crease]
  push_cast
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [m,show (0:ℝ)<((2:ℝ)^b)^3 by positivity]

theorem shallow {n j b : ℕ} {m B ω τ : ℝ} (h : 3*b ≤ 2*j) (hm : 0 < m) (hm' : m ≤ 2^b)
    (hB : 1 ≤ B) (hB' : B ≤ 2^b) (hw : tolerance b ≤ ω) (ht : 0 < τ) :
    let k := shellBits n j
    let σ := rotationSize k
    0 < σ ∧ 0 < sin σ ∧ sin σ < levels (sourceRadius n) (boardWidth n) 0 / 4 ∧
      σ < 1/(1000*m) ∧ 10*m*B*σ < ω/10 ∧
      0 < inset (included (crease k)) τ τ ∧ inset (included (crease k)) τ τ < τ/(100*m) := by
  intro k σ
  have r : 0 < (crease k:ℝ) := by exact_mod_cast zero_lt_one.trans_le (crease_large k)
  have p : 2 ≤ k := by unfold k shellBits sourceBits; omega
  obtain ⟨l,i,s,u⟩ := turn_small p
  have a : 2/(crease k:ℝ) < 4/(crease k:ℝ) := by gcongr; norm_num
  have z : 4/(crease k:ℝ) < 1/(1000*((2:ℝ)^b)^3) := turn_budget h
  have t : 4/(crease k:ℝ) < 1/(1000*m) := by
    refine z.trans_le (one_div_le_one_div_of_le (by positivity) ?_)
    have e := pow_le_pow_right₀ (hB.trans hB') (show 1 ≤ (3:ℕ) by decide)
    rw [pow_one] at e
    exact mul_le_mul_of_nonneg_left (hm'.trans e) (by norm_num)
  have eq : inset (included (crease k)) τ τ = τ*(1/(crease k:ℝ)) := by
    rw [←(included_spec (crease_large k)).2.2.2]
    unfold inset
    ring
  refine ⟨l,i,s.trans (a.trans (turn_level n j)),u.trans t,?_,by rw [eq]; positivity,?_⟩
  · have pp : 0 < B := by linarith
    apply lt_of_lt_of_le _ (div_le_div_of_nonneg_right hw (by norm_num : (0:ℝ) ≤ 10))
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_left (u.trans z)
      (by positivity : 0 < 10*m*B)) _
    calc
      _ ≤ 10*(2:ℝ)^b*2^b*(1/(1000*((2:ℝ)^b)^3)) := by gcongr
      _ = tolerance b/100 := by unfold tolerance; field_simp; ring
      _ ≤ tolerance b/10 := by linarith only [tol_positive b]
  · rw [eq,div_eq_mul_one_div τ]
    apply mul_lt_mul_of_pos_left _ ht
    refine lt_trans (b:=4/(crease k:ℝ)) (by gcongr; norm_num) (t.trans_le ?_)
    exact one_div_le_one_div_of_le (by positivity) (by linarith only [hm])

#print axioms shallow
end SaddleMount.Strip.Source
end
