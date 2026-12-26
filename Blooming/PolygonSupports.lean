import PolygonClip

noncomputable section
namespace SaddlePolygon
open SaddleMount FreeNet

def support (p : Pair) (h k i : ℝ) (J : Band) (t : Fin 3) : Line :=
  if p.tested then
    if t=0 then ⟨k,h-k*i-p.g/32⟩ else
    if t=1 then ⟨k-p.L/4,h-k*i+p.L/4*(p.D*J.lo+i)-p.g/32⟩ else
      ⟨k+p.L/4,h-k*i-p.L/4*(i+p.D*J.hi)-p.g/32⟩
  else ⟨k,h-k*i+p.g⟩

variable {p : Pair} {r h k i x y : ℝ} {J : Band}

theorem support_iff (D : p.Design r) :
    (∀ t, (support p h k i J t).atX x ≤ y) ↔ h+k*(x-i)+p.penalty J (x-i) ≤ y := by
  cases tag : p.tested
  · simp only [support,tag,Bool.false_eq_true,ite_false,Line.atX,Pair.penalty]
    constructor
    · intro h; linarith only [h 0]
    · intro a t; linarith only [a]
  · simp only [support,tag,ite_true,Pair.penalty,Band.dist]
    rw [show p.L/4 * max 0 (max (p.D*J.lo-(x-i)) (x-i-p.D*J.hi)) =
      max 0 (max (p.L/4*(p.D*J.lo-(x-i))) (p.L/4*(x-i-p.D*J.hi))) by
        have hp := div_nonneg D.scales.Lpos.le (by norm_num : (0:ℝ) ≤ 4)
        rw [mul_max_of_nonneg _ _ hp,mul_max_of_nonneg _ _ hp,mul_zero]]
    rw [show ∀ a : ℝ, h+k*(x-i)+(a-p.g/32) ≤ y ↔ a ≤ y-h-k*(x-i)+p.g/32
      from fun a => by constructor <;> intro hh <;> linarith]
    simp only [max_le_iff]
    constructor
    · intro H
      have h0 := H 0
      have h1 := H 1
      have h2 := H 2
      norm_num [Line.atX] at h0 h1 h2
      exact ⟨by linarith,by linarith,by linarith⟩
    · rintro ⟨a,b,c⟩ t
      unfold Line.atX
      split
      · linarith
      split <;> linarith

theorem support_low (D : p.Design r) (hh : |h| ≤ 2*r^18)
    (hk : |k| ≤ 2*r^19) (hi : |i| ≤ 1/r) (hx : |x| ≤ 1/r) (hj : |J.lo| ≤ 4) :
    ∀ t, (support p h k i J t).atX x ≤ r^6/2 := by
  have hr := D.pos
  have h1 := D.tangent hk hi (hx.trans (show (1:ℝ)/r ≤ 7/r by gcongr; norm_num))
  have h2 := Pair.abs_prod (abs_of_pos D.scales.Dpos).le hj
  have d : J.dist p.D (x-i) ≤ 3/r := by
    refine (J.dist_le D.scales.Dpos (t := J.lo) ⟨le_rfl,J.ordered⟩).trans ?_
    have a : 4*p.D ≤ 1/r := by
      rw [D.D,le_div_iff₀ hr]
      linarith only [D.drop 25 0]
    rw [show (3:ℝ)/r = 3*(1/r) by ring]
    apply abs_le.mpr
    constructor <;> linarith only [a,abs_le.mp h2,abs_le.mp hi,abs_le.mp hx]
  have h3 : p.penalty J (x-i) ≤ 2*r^19 := by
    unfold Pair.penalty
    rw [D.g,D.L]
    split
    · have b := mul_le_mul_of_nonneg_left d (pow_pos hr 20).le
      rw [show r^20*(3/r) = 3*r^19 by field_simp] at b
      linarith only [b,pow_pos hr 19,pow_pos hr 44]
    · linarith only [D.drop 44 19,pow_pos hr 19]
  apply (support_iff D).mpr
  linarith only [abs_le.mp hh,abs_le.mp h1,h3,D.drop 18 6,D.drop 19 6,pow_pos hr 6]

variable {E V : Type} (d : Layout E V) (G : Network E V) (j₀ : V)

def rowLines (l : L E) (j : R V × Fin 3) :=
  let p := (d.build G j₀).face l j.1
  support p p.h p.l p.j p.B j.2

def colLines (k : R V) (i : L E × Fin 3) :=
  let p := (d.build G j₀).face i.1 k
  support p (-p.h) p.k p.i p.A i.2

theorem coreL_eq (l : L E) : coreL (d.build G j₀) l =
    clipped 1 (d.jmax+1) (d.r^6) (rowLines d G j₀ l) := by
  ext v
  simp only [coreL,clipped,Set.mem_ofPred_eq,one_mul,Prod.forall]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  exact forall_congr' fun k => (support_iff ((d.valid G j₀).design l k)).symm

theorem coreR_eq (k : R V) : coreR (d.build G j₀) k =
    clipped (-1) (d.imax+1) (d.r^6) (colLines d G j₀ k) := by
  ext v
  simp only [coreR,clipped,Set.mem_ofPred_eq,neg_one_mul,Prod.forall]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr
  · change -(d.r^6) ≤ v.2 ↔ -v.2 ≤ d.r^6
    constructor <;> intro h <;> linarith
  apply forall_congr'
  intro l
  simp only [colLines,Pair.upper]
  rw [support_iff ((d.valid G j₀).design l k)]
  constructor <;> intro h <;> linarith

theorem row_valid (l : L E) : Valid 1 (d.jmax+1) (d.r^6) (rowLines d G j₀ l) := by
  refine ⟨one_mul _,by linarith [d.cols .g],pow_pos d.small.pos _,?_⟩
  rintro ⟨k,t⟩ x h0 h1
  have D := (d.valid G j₀).design l k
  exact support_low D D.h D.l D.j (by rw [abs_of_nonneg h0]; exact h1.trans d.jm)
    (rect_bands G j₀ l k).2.1 t

theorem col_valid (k : R V) : Valid (-1) (d.imax+1) (d.r^6) (colLines d G j₀ k) := by
  refine ⟨by norm_num,by linarith [d.rows .s],pow_pos d.small.pos _,?_⟩
  rintro ⟨l,t⟩ x h0 h1
  have D := (d.valid G j₀).design l k
  exact support_low D (h := -_) (by rw [abs_neg]; exact D.h) D.k D.i
    (by rw [abs_of_nonneg h0]; exact h1.trans d.im) (rect_bands G j₀ l k).1.1 t

end SaddlePolygon
