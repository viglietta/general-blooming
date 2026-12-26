import StripDevelop

noncomputable section
namespace SaddleMount.Strip
open ExplicitNormal EffectivePlane
open EffectivePlane (residual)

variable {a b c n : Plane} {r : ℚ}

theorem cross_independent (ha : dot a.1 a.1 = 1) (hb : dot b.1 b.1 = 1)
    (ne : a.1 ≠ -b.1) (diff : a.1 ≠ b.1) : lift (cross a.1 b.1) ≠ 0 := by
  have eq : dot (cross a.1 b.1) (cross a.1 b.1) =
      dot a.1 a.1 * dot b.1 b.1 - dot a.1 b.1 ^ 2 := by simp [cross,dot]; ring
  have p := positive (sum_ne ne)
  have q := positive (sub_ne_zero.mpr diff)
  rw [spread,ha,hb] at p
  rw [dot_sub,dot_comm a.1,dot_sub,dot_comm b.1 (a.1-_),dot_sub,ha,hb,dot_comm b.1] at q
  have h : 0 < len (lift (cross a.1 b.1)) := by
    rw [lift_len,eq,ha,hb]
    exact_mod_cast (show 0 < 1 * 1 - dot a.1 b.1 ^ 2 by
      linarith only [mul_pos p q])
  intro e
  rw [e] at h
  simp [len,inner] at h

theorem cut (ha : dot a.1 a.1 = 1) (hb : dot b.1 b.1 = 1)
    (ne : a.1 ≠ -b.1) (diff : a.1 ≠ b.1) {x y : R}
    (hx : residual a x = 0) (hy : residual a y = 0)
    (fx : residual b x = 0) (fy : residual b y = 0)
    (lo : residual c x < 0) (hi : 0 < residual c y) :
    det a b c ≠ 0 ∧ ∃ t ∈ Set.Ioo (0:ℝ) 1,
      (1-t) • x + t • y = lift (meet a b c) := by
  have d : det a b c ≠ 0 := by
    intro dz
    have u := adjugate a b c (x-y)
    have v (k : Plane) : inner (x-y) (lift k.1) = residual k x - residual k y := by
      simp [EffectivePlane.residual,inner]; ring
    rw [v a,v b,v c,dz,hx,hy,fx,fy,Rat.cast_zero,sub_zero,zero_smul,zero_smul,zero_smul,
      zero_add,zero_add] at u
    exact (smul_ne_zero (by linarith : residual c x - residual c y ≠ 0)
      (cross_independent ha hb ne diff)) u.symm
  have h : 0 < residual c y - residual c x := by linarith
  let t := -residual c x / (residual c y - residual c x)
  have w : t ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨div_pos (neg_pos.mpr lo) h,(div_lt_one h).mpr (by linarith)⟩
  have form (k : Plane) : residual k ((1-t) • x + t • y) =
      residual k x + t * (residual k y - residual k x) := by
    simp [EffectivePlane.residual,inner]; ring
  exact ⟨d,t,w,unique_meet d (by rw [form,hx,hy]; ring) (by rw [form,fx,fy]; ring)
    (by rw [form,show t * (residual c y - residual c x) = -residual c x from
      div_mul_cancel₀ _ h.ne']; ring)⟩

theorem rim_joint (bs : List Plane) (ha : dot a.1 a.1 = 1) (h : bends 4 bs a)
    (hn : dot n.1 n.1 = 1) (hp : dot n.1 a.1 = 0) (hr : 2 ≤ r)
    (hb : dot b.1 b.1 = 1) (ne : (last bs a).1 ≠ -b.1) (diff : (last bs a).1 ≠ b.1)
    {D : ℝ} (pos : 0 ≤ D) {p x y : R}
    (tx : linked D bs a p x) (ty : linked D bs a p y)
    (hx : residual (last bs a) x = 0) (hy : residual (last bs a) y = 0)
    (fx : residual b x = 0) (fy : residual b y = 0)
    (lo : residual n (unfoldPoint bs a x) < -(5*(bs.length:ℝ)^2 * D / r))
    (hi : 5*(bs.length:ℝ)^2 * D / r < residual n (unfoldPoint bs a y)) :
    let w := last bs a
    let c := path bs a (fresh r a n)
    let d := child w b c
    det w b c ≠ 0 ∧ det w b d ≠ 0 ∧ det w c d ≠ 0 ∧ det b c d ≠ 0 ∧
      (∃ t ∈ Set.Ioo (0:ℝ) 1, (1-t) • x + t • y = lift (meet w b c)) ∧
      meet w b d = meet w b c ∧ (∀ s : ℚ, rear w b d s = rear w b c s) := by
  have hw := last_unit bs ha h
  have hc := (path_error bs ha (fresh_unit r ha hn hp) (fresh_ne r ha hn hp) h).1
  obtain ⟨g,e⟩ := cut hw hb ne diff hx hy fx fy
    ((front_margin bs ha h hn hp hr tx pos hx).1 lo)
    ((front_margin bs ha h hn hp hr ty pos hy).2.2.2 hi)
  obtain ⟨j,k,l⟩ := child_nonflat hw hb ne hc g
  exact ⟨g,j,k,l,e,(child_seam hw hb ne hc g).2⟩

#print axioms rim_joint
end SaddleMount.Strip
end
