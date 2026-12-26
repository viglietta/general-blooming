import EndDistances

namespace SaddleShell.EndShift
noncomputable section
open Real

def firstTwo (P : Point) := (P.1,P.2.1)

theorem locate {P Q X Y : Point} (eq : firstTwo P = firstTwo Q)
    (hx : firstTwo X = (0,0)) (hy : firstTwo Y = (0,0)) (ne : X ≠ Y)
    (h1 : sqDist P X = sqDist Q X) (h2 : sqDist P Y = sqDist Q Y) : P = Q := by
  have ⟨ex,ey⟩ := Prod.mk.inj eq
  have ⟨xx,xy⟩ := Prod.mk.inj hx
  have ⟨yx,yy⟩ := Prod.mk.inj hy
  have nz : X.2.2 ≠ Y.2.2 :=
    fun e => ne (Prod.ext (xx.trans yx.symm) (Prod.ext (xy.trans yy.symm) e))
  refine Prod.ext ex (Prod.ext ey (mul_left_cancel₀ (sub_ne_zero.mpr nz) ?_))
  unfold sqDist at h1 h2
  rw [ex,ey] at h1 h2
  linarith

theorem equal_miter (φ t T : ℝ) (hφ : φ ∈ Set.Icc (4*π/9) (5*π/9)) :
    (inset φ t T)^2+t^2 = (inset φ T t)^2+T^2 := by
  have h (u v : ℝ) : (inLeaf φ u v).1^2 + (inLeaf φ u v).2^2 = u^2+v^2 := by
    simp only [inLeaf]
    linear_combination (u^2+v^2)*sin_sq_add_cos_sq φ
  have e := h (inset φ T t) T
  rw [miter hφ] at e
  exact e

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side} {μ : ℝ}
    {i j k : ι} {m n l : κ}

def world (E : Placement) (A : Corner L μ i j) (t p : ℝ) :=
  E.f (pos A t p)

theorem shifted (A : Corner L μ i j) {D : ℝ}
    (hp : 0 < μ) (h : (L i).shift = -D) (t : ℝ) :
    sectionAt (L i) (pos A t 1) = (D,t) := by
  have hx := A.first
  have hn : (L i).det (L j) ≠ 0 := by
    exact abs_pos.mp (lt_of_lt_of_le hp A.angle)
  have hv := (Side.solve hn).1.trans h
  simp only [sectionAt,pos,Corner.X,Corner.Y,one_mul,Prod.mk.injEq]
  unfold Side.slack at hx ⊢
  exact ⟨by linarith,trivial⟩

theorem at_front (A : Corner L μ i j) (t : ℝ) :
    sectionAt (L i) (pos A t 0) = (0,0) := by
  simpa [sectionAt,pos,Corner.X,Corner.Y] using A.first

theorem match_rear (A : Corner L μ i j) (B : Corner L μ i k)
    (U : Corner K μ m n) (V : Corner K μ m l)
    (hp : 0 < μ) (ne : k ≠ j) (ne' : l ≠ n)
    (E G : Placement) (H : Point ≃ₜ Point)
    (rigid : ∀ P Q, sqDist (H P) (H Q) = sqDist P Q)
    {φ t T : ℝ} (hφ : φ ∈ Set.Icc (4*π/9) (5*π/9))
    (base : ∀ P, firstTwo (H (E.f P)) = sectionAt (L i) P)
    (blade : ∀ P, firstTwo (H (G.f P)) =
      inLeaf φ (sectionAt (K m) P).1 P.2.2)
    (left : world E A t 0 = world G U T 0)
    (right : world E B t 0 = world G V T 0)
    (hl : (L i).shift = -inset φ t T)
    (hk : (K m).shift = -inset φ T t)
    (hm : (K n).shift = adjust (K m) (K n) (inset φ T t)
      (run (L i) (L j) (inset φ t T) (L j).shift)) :
    world E A t 1 = world G U T 1 := by
  let a := run (L i) (L j) (inset φ t T) (L j).shift
  have dj := corner_dist A B t hp ne hl (solve (abs_pos.mp (hp.trans_le A.angle))).symm
  have dn := corner_dist U V T hp ne' hk hm
  have em := equal_miter φ t T hφ
  have el : sqDist (pos A t 0) (pos B t 0) = sqDist (pos U T 0) (pos V T 0) := by
    unfold world at left right
    rw [← E.rigid,left,right,G.rigid]
  apply H.injective
  apply locate (X := H (world E A t 0)) (Y := H (world E B t 0))
  · rw [world,world,base,blade,shifted A hp hl,shifted U hp hk]
    simp only [pos,one_mul]
    exact (miter hφ t T).symm
  · rw [world,base,at_front]
  · rw [world,base,at_front]
  · intro eq
    have eq' := E.injective (H.injective eq)
    have bad : sqDist (pos A t 0) (pos B t 0) = 0 := by
      rw [eq']
      simp [sqDist]
    have hpos := dj.1
    rw [bad,sqrt_zero] at hpos
    exact lt_irrefl _ hpos
  · rw [rigid,rigid]
    calc
      _ = sqDist (pos A t 1) (pos A t 0) := E.rigid _ _
      _ = sqDist (pos U T 1) (pos U T 0) := by rw [dj.2.1,dn.2.1,em]
      _ = _ := by rw [left];exact (G.rigid _ _).symm
  · rw [rigid,rigid]
    calc
      _ = sqDist (pos A t 1) (pos B t 0) := E.rigid _ _
      _ = sqDist (pos U T 1) (pos V T 0) := by rw [dj.2.2,dn.2.2,el,em]
      _ = _ := by rw [right];exact (G.rigid _ _).symm

end
end SaddleShell.EndShift
