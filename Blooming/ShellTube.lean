import ShellMotion
import Mathlib.Data.Finset.Max

namespace SaddleShell
noncomputable section

variable {ι : Type*} {L : ι → Side} {i j : ι} {μ x y p t τ a b R : ℝ}

def radius (μ : ℝ) := μ^10/μ^2

theorem radius_pos (hμ : 0 < μ) : 0 < radius μ := by
  unfold radius
  positivity

theorem thickness (hμ : μ ∈ Set.Ioo (0:ℝ) (1/100))
    (ht : t ≤ (1+μ^4)*(μ^10)^2) : t < radius μ / 2 := by
  have h0 := hμ.1
  have h4 := quarter_power hμ
  have h10 := (scale_separation hμ).2
  have h1 : 1+μ^4 < 2 := by linarith
  have h2 : μ^10 < 1/4 := by linarith [hμ.2]
  have h3 : (1+μ^4)*μ^10 < 1/2 := by
    linarith [mul_lt_mul_of_pos_right h1 (show 0 < μ^10 by positivity)]
  have h4 : μ^10 ≤ radius μ := by
    unfold radius
    rw [le_div_iff₀ (by positivity : 0 < μ^2)]
    exact mul_le_of_le_one_right (by positivity) (by nlinarith [hμ.2])
  linarith [mul_lt_mul_of_pos_right h3 (show 0 < μ^10 by positivity)]

theorem mixture_bound (hp : p ∈ Set.Icc (0:ℝ) 1)
    (ha : |a| ≤ R) (hb : |b| ≤ R) :
    |(1-p)*a+p*b| ≤ R := by
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_mul,abs_of_nonneg hp.1,abs_of_nonneg (sub_nonneg.mpr hp.2)]
  linarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hp.2),
    mul_le_mul_of_nonneg_left hb hp.1]

theorem product_bound (hR : 0 ≤ R) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (ha : |a| ≤ R) : |p*a| ≤ R := by
  rw [abs_mul,abs_of_nonneg hp.1]
  exact (mul_le_mul_of_nonneg_left ha hp.1).trans (mul_le_of_le_one_left hR hp.2)

namespace Panel

theorem corner_travel (F : Panel L μ) (A : Corner L μ i j)
    (hp : p ∈ Set.Icc (0:ℝ) 1) :
    |A.X p-A.X 0| ≤ 6*radius μ ∧ |A.Y p-A.Y 0| ≤ 6*radius μ := by
  have hr := radius_pos F.small.1
  have h := fun N => Side.projection_bound N F.small.1 A.angle (F.bounded i) (F.bounded j)
  have hx := h ⟨1,0,0,0,by norm_num⟩
  have hy := h ⟨0,1,0,0,by norm_num⟩
  have he : 2*(3*μ^10/μ)/μ = 6*radius μ := by
    rw [← mul_div_assoc,div_div,← sq,radius,← mul_div_assoc]
    ring
  simp only [he,one_mul,zero_mul,add_zero,zero_add] at hx hy
  simp only [Corner.X,Corner.Y,zero_mul,add_zero,add_sub_cancel_left]
  exact ⟨product_bound (by positivity) hp hx, product_bound (by positivity) hp hy⟩

theorem side_travel (F : Panel L μ) (hi : OnSide L i x y p) :
    ∃ z w, OnSide L i z w 0 ∧ |x-z| ≤ 6*radius μ ∧ |y-w| ≤ 6*radius μ := by
  obtain ⟨j,k,hjk,⟨A⟩,⟨B⟩⟩ := F.ends i
  have hp : p ∈ Set.Icc (0:ℝ) 1 := hi.1.1
  have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  obtain ⟨u,hu,hx,hy⟩ := (F.edge_exact A B hjk hp).mp hi
  obtain ⟨ha,hb⟩ := F.corner_travel A hp
  obtain ⟨hc,hd⟩ := F.corner_travel B hp
  refine ⟨_,_,(F.edge_exact A B hjk h0).mpr ⟨u,hu,rfl,rfl⟩,?_,?_⟩
  · rw [hx,show (1-u)*A.X p+u*B.X p-((1-u)*A.X 0+u*B.X 0) =
      (1-u)*(A.X p-A.X 0)+u*(B.X p-B.X 0) by ring]
    exact mixture_bound hu ha hc
  · rw [hy,show (1-u)*A.Y p+u*B.Y p-((1-u)*A.Y 0+u*B.Y 0) =
      (1-u)*(A.Y p-A.Y 0)+u*(B.Y p-B.Y 0) by ring]
    exact mixture_bound hu hb hd

theorem descend [Finite ι] (h : (x,y,p) ∈ cell L) :
    (x,y,(0:ℝ)) ∈ cell L ∨ ∃ i q, OnSide L i x y q := by
  classical
  let _ := Fintype.ofFinite ι
  have hp : p ∈ Set.Icc (0:ℝ) 1 := h.1
  have hs : ∀ i, 0 ≤ (L i).slack x y p := h.2
  by_cases hf : ∀ i, 0 ≤ (L i).slack x y 0
  · exact .inl ⟨⟨le_rfl,zero_le_one⟩,hf⟩
  push Not at hf
  obtain ⟨j,hj⟩ := hf
  let B := Finset.univ.filter (fun i => 0 < (L i).shift)
  let f := fun i => -(L i).slack x y 0 / (L i).shift
  have hj' : 0 < (L j).shift := by
    have hh := hs j
    unfold Side.slack at hj hh
    by_contra! h'
    linarith [mul_nonpos_of_nonneg_of_nonpos hp.1 h']
  have hjB : j ∈ B := by simp [B,hj']
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image B f ⟨j,hjB⟩
  have hi' := (Finset.mem_filter.mp hi).2
  have hq : 0 < f i := (div_pos (neg_pos.mpr hj) hj').trans_le (hmax j hjB)
  have he : f i * (L i).shift = -(L i).slack x y 0 := div_mul_cancel₀ _ hi'.ne'
  have hle : f i ≤ p := by
    have hh := hs i
    unfold Side.slack at he hh
    apply le_of_mul_le_mul_right _ hi'
    linarith
  right
  refine ⟨i,f i,⟨⟨hq.le,hle.trans hp.2⟩,?_⟩,?_⟩
  · intro k
    change 0 ≤ (L k).slack x y (f i)
    rcases lt_or_ge 0 (L k).shift with hpos | hneg
    · have hk := (div_le_iff₀ hpos).mp (hmax k (by simp [B,hpos]))
      unfold Side.slack at hk ⊢
      linarith
    · have hh := hs k
      unfold Side.slack at hh ⊢
      linarith [mul_le_mul_of_nonpos_right hle hneg]
  · unfold Side.slack at he ⊢
    linarith

theorem whole_travel [Finite ι] (F : Panel L μ) (h : (x,y,p) ∈ cell L) :
    ∃ z w, (z,w,(0:ℝ)) ∈ cell L ∧ |x-z| ≤ 6*radius μ ∧ |y-w| ≤ 6*radius μ := by
  rcases descend h with hf | ⟨i,q,hi⟩
  · have hr := radius_pos F.small.1
    exact ⟨x,y,hf,by simp; positivity, by simp; positivity⟩
  obtain ⟨z,w,hz,hx,hy⟩ := F.side_travel hi
  exact ⟨z,w,hz.1,hx,hy⟩

theorem gain_le_thickness (ha : 0 < a) (ht : 0 < t) (hτ : τ ∈ Set.Icc (0:ℝ) 1) :
    gain a t τ ≤ t := by
  have hg := gain_nonneg ha t hτ
  nlinarith [gain_length a t hτ,sq_nonneg (τ*t)]

theorem tube_square {z w v : ℝ} (_hr : 0 < R) (hx : |x-z| ≤ 13/2*R)
    (hy : |y-w| ≤ 13/2*R) (hv : |v| ≤ R) :
    sqDist (x,y,v) (z,w,0) ≤ (10*R)^2 := by
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hy 2
  have h3 := pow_le_pow_left₀ (abs_nonneg _) hv 2
  simp only [sq_abs] at h1 h2 h3
  simp only [sqDist,sub_zero]
  nlinarith

theorem strip_tube (F : Panel L μ) (hi : OnSide L i x y p)
    (ha : 0 < (L i).shift) (ht : 0 < t) (ht' : t ≤ radius μ/2)
    (hτ : τ ∈ Set.Icc (0:ℝ) 1) :
    ∃ z w, OnSide L i z w 0 ∧
      sqDist (pose (L i) t τ (x,y,p)) (z,w,0) ≤ (10*radius μ)^2 := by
  obtain ⟨z,w,hz,hx,hy⟩ := F.side_travel hi
  have hp : p ∈ Set.Icc (0:ℝ) 1 := hi.1.1
  have hr := radius_pos F.small.1
  have hg := gain_nonneg ha t hτ
  have hgt := gain_le_thickness ha ht hτ
  have hpg := mul_le_of_le_one_left hg hp.2
  have hinc : ∀ a b n : ℝ, |a-b| ≤ 6*radius μ → |n| ≤ 1 →
      |a+p*gain (L i).shift t τ*n-b| ≤ 13/2*radius μ := by
    intro a b n hab hn
    rw [show a+p*gain (L i).shift t τ*n-b = a-b+p*gain (L i).shift t τ*n by ring]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_of_nonneg (mul_nonneg hp.1 hg)]
    linarith [mul_le_of_le_one_right (mul_nonneg hp.1 hg) hn]
  have hv : |p*τ*t| ≤ radius μ := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hp.1 hτ.1) ht.le)]
    have hh := (mul_le_of_le_one_left hτ.1 hp.2).trans hτ.2
    linarith [mul_le_of_le_one_left ht.le hh]
  refine ⟨z,w,hz,tube_square hr (hinc _ _ _ hx ?_) (hinc _ _ _ hy ?_) hv⟩
  · rw [abs_le]
    constructor <;> nlinarith [(L i).unit,sq_nonneg (L i).b]
  · rw [abs_le]
    constructor <;> nlinarith [(L i).unit,sq_nonneg (L i).a]

theorem cell_tube [Finite ι] (F : Panel L μ) (h : (x,y,p) ∈ cell L)
    (ht : 0 < t) (ht' : t ≤ radius μ/2) :
    ∃ z w, (z,w,(0:ℝ)) ∈ cell L ∧ sqDist (x,y,p*t) (z,w,0) ≤ (10*radius μ)^2 := by
  obtain ⟨z,w,hz,hx,hy⟩ := F.whole_travel h
  have hp : p ∈ Set.Icc (0:ℝ) 1 := h.1
  have hr := radius_pos F.small.1
  refine ⟨z,w,hz,tube_square hr (by linarith) (by linarith) ?_⟩
  rw [abs_of_nonneg (mul_nonneg hp.1 ht.le)]
  linarith [mul_le_of_le_one_left ht.le hp.2]

end Panel
end
end SaddleShell
