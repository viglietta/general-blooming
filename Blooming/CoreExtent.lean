import MountProfiles

noncomputable section
namespace SaddleMount.Pair

variable {p : Pair} {r y z u w : ℝ}

theorem Small.side (S : Small r) {x i a k d : ℝ}
    (hi : |i| ≤ 1/r) (ha : |a| ≤ 3*r^29) (hk : |k| ≤ 2*r^19)
    (hy : |y| ≤ 1/r) (hz : |z| ≤ r^6)
    (hx : x = i + a*y + k*z) (hd : |d| = |x-y|) :
    |x| ≤ 6/r ∧ 0 ≤ 1/r^3 + r^10*d - z ∧ 1/r^3 + r^10*d - z ≤ 2/r^3 := by
  have hr := S.pos
  have h1 := abs_prod ha hy
  rw [show 3*r^29*(1/r) = 3*r^28 by field_simp] at h1
  have h2 := abs_prod hk hz
  have small : 3*r^28 + 2*r^19*r^6 ≤ 5/r := by
    rw [le_div_iff₀ hr]
    linarith only [S.drop 29 0,S.drop 26 0]
  have h3 : |x| ≤ 6/r := by
    rw [show (6:ℝ)/r = 1/r+5/r by ring,hx,abs_le]
    constructor <;> linarith only [abs_le.mp hi,abs_le.mp h1,abs_le.mp h2,small]
  have h4 : |d| ≤ 7/r := by
    rw [hd,show (7:ℝ)/r = 6/r+1/r by ring,abs_le]
    constructor <;> linarith only [abs_le.mp h3,abs_le.mp hy]
  have h5 := abs_prod (abs_of_pos (pow_pos hr 10)).le h4
  rw [show r^10*(7/r) = 7*r^9 by field_simp] at h5
  have h6 : 7*r^9 + r^6 ≤ 1/r^3 := by
    rw [le_div_iff₀ (pow_pos hr 3)]
    linarith only [S.drop 12 0,S.drop 9 0]
  rw [show (2:ℝ)/r^3 = 1/r^3 + 1/r^3 by ring]
  exact ⟨h3,by linarith [abs_le.mp h5,abs_le.mp hz],by linarith [abs_le.mp h5,abs_le.mp hz]⟩

theorem Design.core_extent (D : p.Design r)
    (hy : |y| ≤ 1/r) (hz : z ≤ r^6) (hu : |u| ≤ 1/r) (hw : -(r^6) ≤ w)
    (hl : p.lower y ≤ z) (hr : w ≤ p.upper u) :
    p.Extents r y z u w ∧ 0 ≤ p.depthL r y z ∧ p.depthL r y z ≤ 2/r^3 ∧
    0 ≤ p.depthR r u w ∧ p.depthR r u w ≤ 2/r^3 := by
  have h := D.pos
  have more : (1:ℝ)/r ≤ 7/r := by gcongr; norm_num
  have yl := D.tangent D.l D.j (hy.trans more)
  have ur := D.tangent D.k D.i (hu.trans more)
  have z' : |z| ≤ r^6 := by
    unfold lower at hl
    exact abs_le.mpr ⟨by linarith only [hl,abs_le.mp D.h,abs_le.mp yl,
                                  D.penalty p.B (y-p.j),D.drop 18 6,D.drop 44 6,pow_pos h 6],hz⟩
  have w' : |w| ≤ r^6 := by
    unfold upper at hr
    exact abs_le.mpr ⟨hw,by linarith only [hr,abs_le.mp D.h,abs_le.mp ur,
                                  D.penalty p.A (u-p.i),D.drop 18 6,D.drop 44 6,pow_pos h 6]⟩
  obtain ⟨lx,lq,lq'⟩ := D.side D.i D.α D.k hy z' (x := p.x y z) rfl (d := p.x y z-y) rfl
  obtain ⟨rv,rq,rq'⟩ := D.side D.j D.β (k := -p.l) (by rw [abs_neg]; exact D.l)
    hu w' (x := p.v u w) (by unfold v; ring) (abs_sub_comm u (p.v u w))
  exact ⟨⟨lx,rv,(abs_le.mp hu).2,hl,hr⟩,lq,lq',rq,rq'⟩

end SaddleMount.Pair
