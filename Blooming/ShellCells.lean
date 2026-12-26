import ShellBounds
import Mathlib.Analysis.Convex.Basic

namespace SaddleShell
noncomputable section

structure Side where
  a : ℝ
  b : ℝ
  h : ℝ
  shift : ℝ
  unit : a^2 + b^2 = 1

namespace Side

def det (L M : Side) := L.a*M.b - L.b*M.a

def dx (L M : Side) := (L.shift*M.b - L.b*M.shift)/L.det M
def dy (L M : Side) := (L.a*M.shift - L.shift*M.a)/L.det M
def slack (L : Side) (x y p : ℝ) := L.h+p*L.shift-L.a*x-L.b*y

variable {L M N : Side} {x y p q z w μ B : ℝ}

theorem det_bound (L M : Side) : |L.det M| ≤ 1 := by
  have h : (L.det M)^2+(L.a*M.a+L.b*M.b)^2 = 1 := by
    unfold det
    linear_combination (M.a^2+M.b^2) * L.unit + M.unit
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (L.a*M.a+L.b*M.b)]

theorem solve (h : L.det M ≠ 0) :
    L.a*L.dx M + L.b*L.dy M = L.shift ∧
    M.a*L.dx M + M.b*L.dy M = M.shift := by
  unfold dx dy
  constructor <;> apply mul_right_cancel₀ h <;>
    rw [add_mul,mul_assoc,mul_assoc,div_mul_cancel₀ _ h,div_mul_cancel₀ _ h] <;>
    unfold det <;> ring

theorem corner (h : L.det M ≠ 0) (hl : L.slack x y 0 = 0)
    (hm : M.slack x y 0 = 0) (p : ℝ) :
    L.slack (x+p*L.dx M) (y+p*L.dy M) p = 0 ∧
    M.slack (x+p*L.dx M) (y+p*L.dy M) p = 0 := by
  unfold slack at *
  constructor
  · linear_combination hl - p*(solve h).1
  · linear_combination hm - p*(solve h).2

theorem unique (h : L.det M ≠ 0)
    (hl : L.slack x y p = L.slack z w p)
    (hm : M.slack x y p = M.slack z w p) : x = z ∧ y = w := by
  unfold slack at *
  constructor <;> apply mul_right_cancel₀ h <;> unfold det
  · linear_combination L.b*hm - M.b*hl
  · linear_combination M.a*hl - L.a*hm

theorem corner_dot (N : Side) (h : L.det M ≠ 0) :
    (N.a*L.dx M + N.b*L.dy M)*L.det M =
      L.shift*N.det M + M.shift*L.det N := by
  unfold dx dy
  rw [add_mul,mul_assoc,mul_assoc,div_mul_cancel₀ _ h,div_mul_cancel₀ _ h]
  unfold det
  ring

theorem projection_bound (N : Side) (hμ : 0 < μ) (hd : μ ≤ |L.det M|)
    (hl : |L.shift| ≤ B) (hm : |M.shift| ≤ B) :
    |N.a*L.dx M + N.b*L.dy M| ≤ 2*B/μ := by
  have h := abs_pos.mp (hμ.trans_le hd)
  rw [le_div_iff₀ hμ]
  apply le_trans (mul_le_mul_of_nonneg_left hd (abs_nonneg _))
  rw [← abs_mul,corner_dot N h]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_mul]
  linarith [mul_le_of_le_one_right (abs_nonneg L.shift) (det_bound N M),
    mul_le_of_le_one_right (abs_nonneg M.shift) (det_bound L N)]

theorem length_bound (hμ : 0 < μ) (hd : μ ≤ |L.det M|)
    (hl : |L.shift| ≤ B) (hm : |M.shift| ≤ B) :
    (L.dx M)^2+(L.dy M)^2 ≤ (2*B/μ)^2 := by
  let r := Real.sqrt ((L.dx M)^2+(L.dy M)^2)
  have he : r^2 = (L.dx M)^2+(L.dy M)^2 := Real.sq_sqrt (by positivity)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  rcases hr.eq_or_lt with h | h
  · rw [← he,← h,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  let N : Side := ⟨L.dx M/r,L.dy M/r,0,0,by
    rw [div_pow,div_pow,← add_div,← he,div_self (by positivity)]⟩
  have hproj := projection_bound N hμ hd hl hm
  have hn : N.a*L.dx M + N.b*L.dy M = r := by
    dsimp only [N]
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,← sq,← sq,← he,sq,
      mul_div_cancel_right₀ _ h.ne']
  rw [hn,abs_of_pos h] at hproj
  rw [← he]
  exact pow_le_pow_left₀ hr hproj 2

theorem nonincident (hμ : 0 < μ) (hd : μ ≤ |L.det M|)
    (hl : |L.shift| ≤ B) (hm : |M.shift| ≤ B) (hn : |N.shift| ≤ B)
    (hB : B + 2*B/μ < μ/2) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hs : μ ≤ N.slack x y 0) :
    μ/2 < N.slack (x+p*L.dx M) (y+p*L.dy M) p := by
  have hd' := (abs_le.mp (projection_bound N hμ hd hl hm)).2
  have hu := mul_le_mul_of_nonneg_left hd' hp.1
  have hv := mul_le_mul_of_nonneg_left (abs_le.mp hn).1 hp.1
  have hb := (abs_nonneg _).trans hl
  have hp' := mul_le_of_le_one_left (show 0 ≤ B+2*B/μ by positivity) hp.2
  unfold slack at hs ⊢
  linarith

theorem scale_slack (hμ : μ ∈ Set.Ioo (0:ℝ) (1/100)) :
    3*μ^10/μ + 2*(3*μ^10/μ)/μ < μ/2 := by
  have h0 := hμ.1
  have ha : 3*μ^10/μ ≤ 3*μ^10/μ^2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [hμ.2])
  rw [← mul_div_assoc,div_div,← sq]
  apply lt_of_le_of_lt (add_le_add_left ha _)
  rw [← add_div,div_lt_iff₀ (by positivity : 0 < μ^2)]
  linarith [(scale_separation hμ).1,show 0 < μ^10 by positivity]

end Side

def cell {ι : Type*} (L : ι → Side) : Set (ℝ × ℝ × ℝ) :=
  {P | P.2.2 ∈ Set.Icc (0:ℝ) 1 ∧ ∀ i, 0 ≤ (L i).slack P.1 P.2.1 P.2.2}

theorem cell_convex {ι : Type*} (L : ι → Side) : Convex ℝ (cell L) := by
  rintro ⟨x,y,p⟩ ⟨hp,h⟩ ⟨z,w,q⟩ ⟨hq,g⟩ a b ha hb hab
  change p ∈ Set.Icc (0:ℝ) 1 at hp
  change q ∈ Set.Icc (0:ℝ) 1 at hq
  change a*p+b*q ∈ Set.Icc (0:ℝ) 1 ∧ ∀ i,
    0 ≤ (L i).slack (a*x+b*z) (a*y+b*w) (a*p+b*q)
  refine ⟨⟨add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb hq.1),
    by nlinarith [hp.2,hq.2]⟩,?_⟩
  intro i
  have h1 := mul_nonneg ha (h i)
  have h2 := mul_nonneg hb (g i)
  change 0 ≤ a*(L i).slack x y p at h1
  change 0 ≤ b*(L i).slack z w q at h2
  unfold Side.slack at *
  linarith [congrArg (fun u => u*(L i).h) hab]

def trapezoid (a b c d : ℝ) : Set (ℝ × ℝ) :=
  {P | P.2 ∈ Set.Icc (0:ℝ) 1 ∧
    P.1 ∈ Set.Icc ((1-P.2)*a+P.2*c) ((1-P.2)*b+P.2*d)}

theorem trapezoid_convex (a b c d : ℝ) : Convex ℝ (trapezoid a b c d) := by
  rintro ⟨x,p⟩ ⟨hp,h⟩ ⟨y,q⟩ ⟨hq,g⟩ u v hu hv huv
  dsimp only at hp h hq g
  change u*p+v*q ∈ Set.Icc (0:ℝ) 1 ∧ u*x+v*y ∈ Set.Icc
    ((1-(u*p+v*q))*a+(u*p+v*q)*c) ((1-(u*p+v*q))*b+(u*p+v*q)*d)
  refine ⟨⟨add_nonneg (mul_nonneg hu hp.1) (mul_nonneg hv hq.1),
    by nlinarith [hp.2,hq.2]⟩,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left h.1 hu,mul_le_mul_of_nonneg_left g.1 hv,
      congrArg (fun w => w*a) huv]
  · linarith [mul_le_mul_of_nonneg_left h.2 hu,mul_le_mul_of_nonneg_left g.2 hv,
      congrArg (fun w => w*b) huv]

theorem trapezoid_width {a b c d p : ℝ} (h1 : a < b) (h2 : c < d)
    (hp : p ∈ Set.Icc (0:ℝ) 1) :
    (1-p)*a+p*c < (1-p)*b+p*d := by
  rcases hp.1.eq_or_lt with h | h
  · rw [← h]
    linarith
  linarith [mul_lt_mul_of_pos_left h2 h,
    mul_le_mul_of_nonneg_left h1.le (sub_nonneg.mpr hp.2)]

end
end SaddleShell
