import IntegerTrianglePair
import Mathlib.Analysis.SpecificLimits.Basic

namespace SaddleMount.TrianglePair.Approx
open Filter Topology ExplicitNormal EffectivePlane
noncomputable section

theorem inner_tendsto {a b : ℕ → R} {A B : R}
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B)) :
    Tendsto (fun i => inner (a i) (b i)) atTop (𝓝 (inner A B)) :=
  ((ha.fst_nhds.mul hb.fst_nhds).add (ha.snd_nhds.fst_nhds.mul hb.snd_nhds.fst_nhds)).add
    (ha.snd_nhds.snd_nhds.mul hb.snd_nhds.snd_nhds)

theorem len_tendsto {a : ℕ → R} {A : R} (ha : Tendsto a atTop (𝓝 A)) :
    Tendsto (fun i => len (a i)) atTop (𝓝 (len A)) := inner_tendsto ha ha

theorem err_tendsto {a : ℕ → R} {A : R} (ha : Tendsto a atTop (𝓝 A)) :
    Tendsto (fun i => err (a i) A) atTop (𝓝 0) := by
  simpa [err,len,inner] using len_tendsto (ha.sub (tendsto_const_nhds (x:=A)))

theorem length_positive {z : R} (h : z ≠ 0) : 0 < len z := by
  by_contra! hn
  simp only [len,inner] at hn
  apply h
  ext
  · change z.1 = 0
    nlinarith [sq_nonneg z.2.1,sq_nonneg z.2.2]
  · change z.2.1 = 0
    nlinarith [sq_nonneg z.1,sq_nonneg z.2.2]
  · change z.2.2 = 0
    nlinarith [sq_nonneg z.1,sq_nonneg z.2.1]

theorem error_dist (x y : R) : dist x y ^ 2 ≤ err x y := by
  simp only [Prod.dist_eq,Real.dist_eq,err,len,inner,Prod.fst_sub,Prod.snd_sub]
  rcases max_choice |x.1 - y.1| (max |x.2.1 - y.2.1| |x.2.2 - y.2.2|) with h | h
  · rw [h,sq_abs]
    nlinarith [sq_nonneg (x.2.1 - y.2.1),sq_nonneg (x.2.2 - y.2.2)]
  rw [h]
  rcases max_choice |x.2.1 - y.2.1| |x.2.2 - y.2.2| with e | e
  · rw [e,sq_abs]
    nlinarith [sq_nonneg (x.1 - y.1),sq_nonneg (x.2.2 - y.2.2)]
  · rw [e,sq_abs]
    nlinarith [sq_nonneg (x.1 - y.1),sq_nonneg (x.2.1 - y.2.1)]

theorem of_error_le {a : ℕ → R} {A : R} {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (h : ∀ᶠ i in atTop, err (a i) A ≤ e i) :
    Tendsto a atTop (𝓝 A) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h,he.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with i b c
  have hl : dist (a i) A ^ 2 < ε^2 := lt_of_le_of_lt ((error_dist _ _).trans b) c
  nlinarith [dist_nonneg (x:=a i) (y:=A)]

theorem step_tendsto : Tendsto step atTop (𝓝 0) := by
  unfold step
  simpa only [one_div,inv_pow] using
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)

theorem approximants {u : R} (hu : len u = 1) :
    ∃ x : ℕ → V, (∀ i, Bound i (x i)) ∧ Tendsto (fun i => lift (x i)) atTop (𝓝 u) := by
  choose x b h using approximate hu
  refine ⟨x,b,of_error_le (e:=fun i => 3 * step i^2) ?_ (Eventually.of_forall h)⟩
  simpa using (step_tendsto.pow 2).const_mul 3

theorem lift_sub (x y : V) : lift (x-y) = lift x - lift y := by
  simp [lift]

theorem pencil_tendsto {p q n x : ℕ → V} {P Q u : R}
    (hp : Tendsto (fun i => lift (p i)) atTop (𝓝 P))
    (hq : Tendsto (fun i => lift (q i)) atTop (𝓝 Q))
    (hne : P ≠ Q) (hu : len u = 1) (hor : inner (Q-P) u = 0)
    (hx : Tendsto (fun i => lift (x i)) atTop (𝓝 u))
    (hs : ∀ᶠ i in atTop, Seed (p i) (q i) (n i)) :
    Tendsto (fun i => lift (pencil (n i) (p i) (q i) (x i)).1) atTop (𝓝 u) ∧
    Tendsto (fun i => ((pencil (n i) (p i) (q i) (x i)).2 : ℝ)) atTop (𝓝 (inner P u)) := by
  let v := fun i => q i - p i
  have hv : Tendsto (fun i => lift (v i)) atTop (𝓝 (Q-P)) := by
    simpa only [v,lift_sub] using hq.sub hp
  have hlen := len_tendsto hv
  have pos : 0 < len (Q-P) := length_positive (sub_ne_zero.mpr hne.symm)
  let δ := fun i => err (lift (v i)) (Q-P) / len (lift (v i))
  let ε := fun i => err (lift (x i)) u
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa only [zero_div] using! (err_tendsto hv).div hlen pos.ne'
  have total : Tendsto (fun i => ε i + δ i) atTop (𝓝 0) := by
    simpa only [zero_add] using (err_tendsto hx).add hδ
  have good : Tendsto (fun i => lift (pencil (n i) (p i) (q i) (x i)).1) atTop (𝓝 u) := by
    apply of_error_le (e:=fun i => 22 * (ε i + δ i))
    · simpa only [mul_zero] using total.const_mul 22
    filter_upwards [hs,hlen.eventually (lt_mem_nhds pos),
      total.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with i seed_i hi small
    have nv : v i ≠ 0 := by
      intro h
      simp [h,lift,len,inner] at hi
    have hperp : dot (v i) (n i) = 0 := by
      rw [show v i = q i - p i by rfl,dot_sub,seed_i.2,sub_self]
    have rel : err (lift (v i)) (Q-P) ≤ δ i * len (lift (v i)) :=
      (div_mul_cancel₀ _ (ne_of_gt hi)).symm.le
    exact (transmitted_error seed_i.1 nv hperp hu hor rel
      (show err (lift (x i)) u ≤ ε i from le_rfl) (le_of_lt small)).2.2
  refine ⟨good,?_⟩
  simpa only [pencil,lift_dot] using inner_tendsto hp good

#print axioms approximants
#print axioms pencil_tendsto
end
end SaddleMount.TrianglePair.Approx
