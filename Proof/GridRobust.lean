import GridGeneral

noncomputable section
namespace SaddleMount.TrianglePair.Approx.Grid
open EffectivePlane ExplicitNormal TriangleTree.Deform

theorem tag_ne {i j k : ℕ} (hi : i ≤ 2^k) (hj : j ≤ 2^k) (ne : i ≠ j) (x y : I) :
    (tag k x i).1 ≠ (tag k y j).1 := by
  intro e
  have h := (tag_mod k x i).1.symm
  rw [e] at h
  have r : Int.ModEq (modulus k) (i:ℤ) (j:ℤ) := h.trans (tag_mod k y j).1
  have a : (i:ℤ) < modulus k := by simpa using (id_small hi (j:=1) (by decide)).2
  have b : (j:ℤ) < modulus k := by simpa using (id_small hj (j:=1) (by decide)).2
  rw [Int.ModEq,Int.emod_eq_of_lt (by positivity) a,Int.emod_eq_of_lt (by positivity) b] at r
  exact ne (by exact_mod_cast r)

theorem first_difference {i j : ℤ} (p : ℕ) (ne : i ≠ j) :
    step p ≤ |(fraction p i:ℝ)-(fraction p j:ℝ)| := by
  have d := abs_pos.mpr (sub_ne_zero.mpr ne)
  have h : (1:ℝ) ≤ |(i:ℝ)-j| := by exact_mod_cast (show (1:ℤ) ≤ |i-j| by omega)
  rw [fraction_spec,fraction_spec,← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^p)]
  exact div_le_div_of_nonneg_right h (by positivity)

theorem point_separation {i j k : ℕ} (b : ℕ) (x y : R)
    (hi : i ≤ 2^k) (hj : j ≤ 2^k) (ne : i ≠ j) :
    step (tier b k)^2 ≤ len (lift (point b k x i) - lift (point b k y j)) := by
  let u := lift (point b k x i)
  let v := lift (point b k y j)
  have e : step (tier b k) ≤ |u.1-v.1| :=
    first_difference _ (tag_ne hi hj ne (coarse b x) (coarse b y))
  have h := pow_le_pow_left₀ (step_pos _).le e 2
  rw [sq_abs,sq (u.1-v.1)] at h
  change _ ≤ len (u-v)
  simp only [len,inner,Prod.fst_sub,Prod.snd_sub]
  linarith only [h,mul_self_nonneg (u.2.1-v.2.1),mul_self_nonneg (u.2.2-v.2.2)]

theorem square_close {x y : R} {b : ℕ} (h : dist x y < step b) :
    err x y ≤ 3 * step b ^ 2 := by
  simp only [Prod.dist_eq,Real.dist_eq,max_lt_iff] at h
  have t {z : ℝ} (r : |z| < step b) : z * z ≤ step b^2 := by
    rw [← sq]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) r.le 2
  simp only [err,len,inner,Prod.fst_sub,Prod.snd_sub]
  linarith only [t h.1,t h.2.1,t h.2.2]

theorem norm_bound {x y : R} {B b : ℕ} (h : dist x y < step b) (g : ‖y‖ ≤ 2^B) :
    ‖x‖ ≤ 2^(B+1) := by
  rw [dist_eq_norm] at h
  have a := norm_add_le (x-y) y
  rw [sub_add_cancel] at a
  rw [pow_succ]
  linarith only [g,a,h,step_small b,one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=B)]

variable {α : Type}

structure Robust (b B p : ℕ) (f : α → R) (q : α → V) : Prop extends Fits b B p f q where
  separation : ∀ i j : α, i ≠ j → step p^2 ≤ len (lift (q i) - lift (q j))
  size : ∀ i, ‖lift (q i)‖ ≤ 2^(B+1)
  error : ∀ i, err (lift (q i)) (f i) ≤ 3 * step b ^ 2
  regular : General (fun i => lift (q i))

theorem robust_grid {k B : ℕ} (b : ℕ) {f : α → R} {n : α → ℕ}
    (h : ∀ i, ‖f i‖ ≤ 2^B) (inj : Function.Injective n) (bound : ∀ i, n i ≤ 2^k) :
    Robust b B (tier b k) f (fun i => point b k (f i) (n i)) := by
  have r := build b h inj bound
  exact ⟨r, fun i j e => point_separation b _ _ (bound i) (bound j) (inj.ne e),
    fun i => norm_bound (r.close i) (h i),fun i => square_close (r.close i),r.clear.general⟩

theorem robust_regularize {B : ℕ} [Fintype α] (b : ℕ) {f : α → R} (h : ∀ i, ‖f i‖ ≤ 2^B) :
    ∃ q : α → V, Robust b B (costs b (Fintype.card α)) f q := by
  let n := fun i => (Fintype.equivFin α i).val
  have inj : Function.Injective n := (Fin.val_injective).comp (Fintype.equivFin α).injective
  exact ⟨_,robust_grid b h inj (fun i => rank_size (Fintype.equivFin α i).isLt)⟩

theorem robust_list {B : ℕ} (b : ℕ) {xs : List R} (h : ∀ x ∈ xs, ‖x‖ ≤ 2^B) :
    Robust b B (costs b xs.length) xs.get
      (fun i => point b xs.length.log2.succ (xs.get i) i.val) :=
  robust_grid b (fun i => h _ (List.get_mem xs i)) Fin.val_injective (fun i => rank_size i.isLt)

#print axioms robust_regularize
#print axioms robust_list

end SaddleMount.TrianglePair.Approx.Grid
end
