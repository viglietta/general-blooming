import ShellTurn

namespace SaddleShell
noncomputable section
open Real

def volume (A B C : Point) : ℝ :=
  A.1*(B.2.1*C.2.2-B.2.2*C.2.1)
    - A.2.1*(B.1*C.2.2-B.2.2*C.1) + A.2.2*(B.1*C.2.1-B.2.1*C.1)

variable {μ t T D a b c d e φ : ℝ}

theorem ordinary_corner {L M : Side} (hd : μ ≤ |L.det M|) (hμ : 0 < μ)
    (ht : 0 < t) (x y : ℝ) :
    volume (-L.b,L.a,0) (-M.b,M.a,0) (x,y,t) ≠ 0 := by
  have he : volume (-L.b,L.a,0) (-M.b,M.a,0) (x,y,t) = (L.det M)*t := by
    simp only [volume,Side.det]
    ring
  rw [he]
  exact mul_ne_zero (abs_pos.mp (hμ.trans_le hd)) ht.ne'

theorem base_fold (ht : 0 < t) (x y : ℝ) :
    volume (1,0,0) (0,1,0) (x,y,t) ≠ 0 := by
  simpa [volume] using ht.ne'

theorem active_fold (hφ : φ ∈ Set.Icc (4*π/9) (5*π/9)) :
    volume (1,0,0) (cos φ,sin φ,0) (0,0,1) ≠ 0 := by
  simpa [volume] using (show sin φ ≠ 0 by linarith [(initial_section hφ).2.2])

theorem endpoint_fold (hμ : μ ∈ Set.Ioo (0:ℝ) (1/100))
    (hφ : φ ∈ Set.Icc (4*π/9) (5*π/9))
    (ha : a ∈ Set.Icc μ 1) (hc : c ∈ Set.Icc μ 1)
    (hb : b ≤ 1) (hd : d ≤ 1)
    (ht : t ∈ Set.Icc 0 ((1+μ^4)*(μ^10)^2))
    (hT : T ∈ Set.Icc 0 ((1+μ^4)*(μ^10)^2))
    (he : μ^10/2 < e) :
    0 < volume (a,0,b) (c*cos φ,c*sin φ,d) (inset φ t T,t,e) := by
  have h0 := hμ.1
  have ha' := h0.trans_le ha.1
  have hc' := h0.trans_le hc.1
  have hs := (initial_section hφ).2.2
  have hsin : 0 < sin φ := by linarith
  have hi : inset φ t T*sin φ = T+t*cos φ := div_mul_cancel₀ _ hsin.ne'
  have hvol : volume (a,0,b) (c*cos φ,c*sin φ,d) (inset φ t T,t,e) =
      a*c*sin φ*e-a*d*t-b*c*T := by
    simp only [volume]
    linear_combination -b*c*hi
  have he' : 0 < e := (by positivity : 0 < μ^10/2).trans he
  have hl := mul_le_mul ha.1 hc.1 h0.le ha'.le
  have hl' := mul_le_mul hl hs (by norm_num) (mul_nonneg ha'.le hc'.le)
  have hl'' := mul_le_mul hl' he.le (by positivity) (by positivity)
  have h1 := mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right ha'.le hd).trans ha.2) ht.1
  have h2 := mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_left hc'.le hb).trans hc.2) hT.1
  have h3 := mul_le_mul_of_nonneg_right
    (show 1+μ^4 ≤ 2 by linarith [quarter_power hμ]) (sq_nonneg (μ^10))
  have hm : 1000*μ^10 < μ^2 := by
    have h := mul_lt_mul_of_pos_left hμ.2 (show 0 < μ^2 by positivity)
    linarith [(scale_separation hμ).1,sq_nonneg μ]
  rw [hvol]
  linarith [ht.2,hT.2,mul_lt_mul_of_pos_right hm (show 0 < μ^10 by positivity),
    sq_nonneg (μ^10)]

def orient (A B C : ℝ × ℝ) : ℝ :=
  (B.1-A.1)*(C.2-A.2)-(B.2-A.2)*(C.1-A.1)

theorem trapezoid_angles (h : a < b) (g : c < d) (ht : 0 < t) :
    0 < orient (a,0) (b,0) (d,t) ∧ 0 < orient (b,0) (d,t) (c,t) ∧
    0 < orient (d,t) (c,t) (a,0) ∧ 0 < orient (c,t) (a,0) (b,0) := by
  simp only [orient]
  have h1 := mul_pos (sub_pos.mpr h) ht
  have h2 := mul_pos (sub_pos.mpr g) ht
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end
end SaddleShell
