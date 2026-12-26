import EffectivePlaneShell

noncomputable section
namespace SaddleMount.EffectivePlane
open ExplicitNormal FreeNet.BitGrid

variable {a b c : Plane} {t : ℚ}

theorem seam_lower (h : det a b c ≠ 0) (ha : dot a.1 a.1 = 1) (t : ℚ) :
    (t:ℝ)^2 ≤ len (lift (rear a b c t - meet a b c)) := by
  have start := (incidence h).1
  have stop : dot (rear a b c t) a.1 = a.2+t :=
    (incidence (a:=offset a t) (b:=offset b t) (c:=c) h).1
  have le := cauchy (u:=lift a.1) (by rw [lift_len,ha,Rat.cast_one])
    (lift (rear a b c t - meet a b c))
  rwa [lift_dot,dot_sub,start,stop,add_sub_cancel_left] at le

theorem corner_error (p q : V) (p₀ q₀ : R) :
    err (lift (q-p)) (q₀-p₀) ≤ 2*(err (lift p) p₀ + err (lift q) q₀) := by
  have h := nonneg ((lift p - p₀) + (lift q - q₀))
  have sub : lift (q-p) = lift q - lift p := by ext <;> simp [lift]
  rw [sub]
  simp [err,len,inner] at h ⊢
  linarith only [h]

theorem relative (h : det a b c ≠ 0) (ha : dot a.1 a.1 = 1)
    {p₀ q₀ : R} {m : ℕ}
    (ep : err (lift (meet a b c)) p₀ ≤ step (m+5)^2 * (t:ℝ)^2)
    (eq : err (lift (rear a b c t)) q₀ ≤ step (m+5)^2 * (t:ℝ)^2) :
    err (lift (rear a b c t - meet a b c)) (q₀-p₀) ≤
      step (m+4)^2 * len (lift (rear a b c t - meet a b c)) := by
  apply (corner_error _ _ _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (seam_lower h ha t) (sq_nonneg _))
  have e : step (m+4) = 2 * step (m+5) := by
    unfold step
    rw [pow_succ (2:ℝ) (m+4)]
    ring
  rw [e]
  linarith only [ep,eq]

theorem realization
    (h : det a b c ≠ 0) (ht : t ≠ 0) (hc : dot c.1 c.1 = 1)
    (ha : dot a.1 a.1 = 1) (hb : dot b.1 b.1 = 1)
    {u p₀ q₀ : R} (hu : len u = 1) (hv : inner (q₀-p₀) u = 0) (m : ℕ)
    (ep : err (lift (meet a b c)) p₀ ≤ step (m+5)^2 * (t:ℝ)^2)
    (eq : err (lift (rear a b c t)) q₀ ≤ step (m+5)^2 * (t:ℝ)^2)
    (tr : step m^2 < inner u (lift (cross a.1 b.1))^2)
    {k : ℕ} (ba : planeBound k a) (bb : planeBound k b) (bc : planeBound k c)
    (bt : Height k t) :
    ∃ x : V, Bound (m+4) x ∧ err (lift x) u ≤ 3*step (m+4)^2 ∧
    let d := pass a b c t x
    dot d.1 d.1 = 1 ∧ err (lift d.1) u ≤ step m^2 ∧ det a b d ≠ 0 ∧
    meet a b d = meet a b c ∧ rear a b d t = rear a b c t ∧
    planeBound (121140*(k+m+4)+82178) d := by
  obtain ⟨x,bx,ex⟩ := approximate hu (m+4)
  have high := pass_height (k:=k+m+4) (ba.mono (by omega)) (bb.mono (by omega))
    (bc.mono (by omega)) (bt.mono (by omega)) (bx.mono (by omega))
  have z := shell_step h ht hc ha hb hu hv m (relative h ha ep eq) tr ex
  exact ⟨x,bx,ex,z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2,high⟩

theorem offset_error (p n : V) (p₀ u : R) (hn : dot n n = 1) :
    ((dot p n : ℝ) - inner p₀ u)^2 ≤
      2*(err (lift p) p₀ + len p₀ * err (lift n) u) := by
  let r := inner (lift p-p₀) (lift n)
  let s := inner p₀ (lift n-u)
  have e : (dot p n : ℝ) - inner p₀ u = r + s := by
    rw [← lift_dot]
    simp [r,s,inner]; ring
  have hr : r^2 ≤ err (lift p) p₀ :=
    cauchy (u:=lift n) (by rw [lift_len,hn,Rat.cast_one]) _
  have hs : s^2 ≤ len p₀ * err (lift n) u := cauchy_all _ _
  rw [e]
  linarith only [hr,hs,sq_nonneg (r-s)]

#print axioms realization
#print axioms offset_error
end SaddleMount.EffectivePlane
