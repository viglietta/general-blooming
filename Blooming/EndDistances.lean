import EndShift
namespace SaddleShell.EndShift
noncomputable section
open Real

def n (L : Side) (x y : ℝ) := L.a*x+L.b*y
def along (L M : Side) (x y : ℝ) :=
  (-L.b*x+L.a*y) * (|L.det M| / L.det M)

theorem unit_sign {k : ℝ} (h : k ≠ 0) : (|k|/k)^2 = 1 := by
  rw [div_pow,sq_abs,div_self (pow_ne_zero 2 h)]

theorem pythagoras {L M : Side} (ne : L.det M ≠ 0) (x y : ℝ) :
    x^2+y^2 = n L x y ^2 + along L M x y ^2 := by
  rw [along,mul_pow,unit_sign ne,n]
  linear_combination -(x^2+y^2)*L.unit

theorem along_pos {L M : Side} {x y : ℝ} (ne : L.det M ≠ 0)
    (hz : n L x y = 0) (hm : 0 < n M x y) : 0 < along L M x y := by
  have eq : (-L.b*x+L.a*y)*L.det M = n M x y := by
    unfold n at *
    unfold Side.det
    linear_combination (M.a*x+M.b*y)*L.unit - (L.a*M.a+L.b*M.b)*hz
  unfold along
  rw [show |L.det M| / L.det M = L.det M / |L.det M| by
    rw [div_eq_div_iff ne (abs_ne_zero.mpr ne)]
    simpa only [pow_two] using sq_abs (L.det M)]
  rw [← mul_div_assoc,eq]
  exact div_pos hm (abs_pos.mpr ne)

theorem along_delta {L M : Side} {D a : ℝ}
    (ne : L.det M ≠ 0) (hl : L.shift = -D) (hm : M.shift = adjust L M D a) :
    along L M (L.dx M) (L.dy M) = a := by
  rw [along,displacement ne hl hm,mul_assoc,← pow_two,unit_sign ne,mul_one]

variable {ι : Type*} {L : ι → Side} {μ D a : ℝ} {i j k : ι}

def pos (A : Corner L μ i j) (t p : ℝ) : Point := (A.X p,A.Y p,p*t)

theorem corner_dist (A : Corner L μ i j) (B : Corner L μ i k) (t : ℝ)
    (hp : 0 < μ) (ne : k ≠ j)
    (hl : (L i).shift = -D) (hm : (L j).shift = adjust (L i) (L j) D a) :
    let len := √(sqDist (pos A t 0) (pos B t 0))
    0 < len ∧
    sqDist (pos A t 1) (pos A t 0) = D^2 + t^2 + a^2 ∧
    sqDist (pos A t 1) (pos B t 0) = D^2 + t^2 + (a+len)^2 := by
  intro len
  let x := A.x-B.x
  let y := A.y-B.y
  let u := (L i).dx (L j)
  let v := (L i).dy (L j)
  have det := abs_pos.mp (hp.trans_le A.angle)
  have hx : n (L i) x y = 0 := by
    have hl := A.first
    have hr := B.first
    unfold n x y
    unfold Side.slack at hl hr
    linarith
  have hy : 0 < n (L j) x y := by
    have hl := A.second
    have hr := B.margin j A.different ne
    unfold Side.slack at hl hr
    unfold n x y
    linarith
  have hu : n (L i) u v = -D := (Side.solve det).1.trans hl
  have hv : along (L i) (L j) u v = a := along_delta det hl hm
  have h := along_pos det hx hy
  have el : len = along (L i) (L j) x y := by
    have hh : sqDist (pos A t 0) (pos B t 0) = x^2+y^2 := by
      simp [x,y,sqDist,pos,Corner.X,Corner.Y]
    unfold len
    rw [hh,pythagoras det,hx,zero_pow (by decide : 2 ≠ 0),zero_add,sqrt_sq h.le]
  rw [el]
  have dist := pythagoras det u v
  rw [hu,hv] at dist
  have dist' := pythagoras det (x+u) (y+v)
  rw [show n (L i) (x+u) (y+v) = -D by rw [← hu]; unfold n at *;linarith,
    show along (L i) (L j) (x+u) (y+v) = a+along (L i) (L j) x y by
      rw [← hv];unfold along;ring] at dist'
  refine ⟨h,?_,?_⟩
  · simp only [sqDist,pos,Corner.X,Corner.Y,zero_mul,one_mul,add_zero,add_sub_cancel_left,sub_zero]
    unfold u v at dist
    linarith
  · simp only [sqDist,pos,Corner.X,Corner.Y,zero_mul,one_mul,add_zero,sub_zero]
    unfold u v x y at *
    linarith

end
end SaddleShell.EndShift
