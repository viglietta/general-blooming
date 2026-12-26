import IntegerTrianglePair

noncomputable section
namespace SaddleMount.TrianglePair.Flat
open ExplicitNormal EffectivePlane

theorem gram (a b n : V) :
    vol a b n ^ 2 = (dot a a * dot b b - dot a b ^ 2) * dot n n -
      dot a a * dot b n ^ 2 - dot b b * dot a n ^ 2 + 2 * dot a b * dot a n * dot b n := by
  unfold vol dot
  ring

theorem area {p q r n : V} (f : Face p q r n) :
    vol (q-p) (r-p) n ^ 2 =
      dot (q-p) (q-p) * dot (r-p) (r-p) - dot (q-p) (r-p) ^ 2 := by
  rw [gram, f.1.1, dot_sub q p n, dot_sub r p n, ← f.1.2, ← f.2.2, sub_self]
  ring

def det (d e : R) := d.1 * e.2.1 - d.2.1 * e.1

theorem planar {d e : R} (p : d.2.2 = 0) (q : e.2.2 = 0) :
    det d e ^ 2 = len d * len e - inner d e ^ 2 := by
  unfold len inner det
  rw [p,q]
  ring

def locate (a b : V) (u v : ℚ) : V :=
  (a.1 + u*(b.1-a.1) - v*(b.2.1-a.2.1),a.2.1 + u*(b.2.1-a.2.1) + v*(b.1-a.1),0)

theorem solve (a b : V) (x : R) (flat : x.2.2 = 0)
    (hz : (lift b - lift a).2.2 = 0)
    {k : ℚ} (nz : k ≠ 0) (kk : len (lift b - lift a) = (k:ℝ))
    {u v : ℚ} (hu : inner (lift b - lift a) (x-lift a) = (u:ℝ))
    (hv : det (lift b - lift a) (x-lift a) = (v:ℝ)) :
    lift (locate a b (u/k) (v/k)) = x := by
  have kn : (k:ℝ) ≠ 0 := by exact_mod_cast nz
  simp only [len,inner,hz] at kk hu
  unfold det at hv
  ext <;> simp only [locate,lift,Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_div,
    Rat.cast_zero,flat] <;> field_simp <;> rw [←hu,←hv,←kk] <;>
    simp only [lift,Prod.fst_sub,Prod.snd_sub] <;> ring

theorem third {p q r n : V} (f : Face p q r n) (ne : q ≠ p)
    (a b : V) (x : R) (ha : a.2.2 = 0) (hb : b.2.2 = 0) (hx : x.2.2 = 0)
    (ab : err (lift b) (lift a) = (distSq q p:ℝ))
    (ax : err x (lift a) = (distSq r p:ℝ))
    (bx : err x (lift b) = (distSq r q:ℝ)) :
    ∃ t : ℚ, (t = vol (q-p) (r-p) n ∨ t = -vol (q-p) (r-p) n) ∧
      lift (locate a b (dot (q-p) (r-p) / distSq q p) (t / distSq q p)) = x := by
  have h : inner (lift b - lift a) (x - lift a) = (dot (q-p) (r-p):ℝ) := by
    simp [err,len,distSq,inner,dot] at ab ax bx ⊢
    linarith
  have z : (lift b - lift a).2.2 = 0 := by simp [lift,ha,hb]
  have zz : (x - lift a).2.2 = 0 := by simp [lift,ha,hx]
  have d : det (lift b - lift a) (x-lift a) ^ 2 = ((vol (q-p) (r-p) n : ℚ) : ℝ) ^ 2 := by
    unfold err at ab ax
    rw [planar z zz,ab,ax,h,← Rat.cast_pow,← Rat.cast_pow,area f]
    simp [distSq]
  have k : distSq q p ≠ 0 := (positive (sub_ne_zero.mpr ne)).ne'
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp d with e|e
  · exact ⟨_,Or.inl rfl,solve a b x hx z k ab h e⟩
  · exact ⟨_,Or.inr rfl,solve a b x hx z k ab h (by rw [Rat.cast_neg]; exact e)⟩

#print axioms third
end SaddleMount.TrianglePair.Flat
end
