import DividerPoseSafeCore
import DividerSpineMount

noncomputable section
namespace FreeNet.Distributed.Twelve.Front
open SaddleKin SaddleMount
open scoped Classical
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512

variable {r D₀ q : ℝ} {n : ℕ} {I : SingleCut.Instance n}
variable {d : Side} {R : Rail r} {x : SaddlePolygon.Point}
open DividerSpine

theorem pitch_floor (S : Twelve.Scale I r D₀) {m : ℕ} (h : m ≤ 4*groups I) :
    r ≤ pitch m := by
  have hr := S.left.pos
  have hd := S.large
  have dp : 0 < D₀ := by linarith only [hd]
  have u : (16:ℝ)^m ≤ (1000*D₀)^(2*groups I) := by
    calc
      _ ≤ (16:ℝ)^(2*(2*groups I)) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = ((16:ℝ)^2)^(2*groups I) := pow_mul _ _ _
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith only [hd]) _
  have w := S.small _ (le_refl (2*groups I))
  unfold levels at w
  unfold pitch
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (pow_pos hr 44)
  have v := mul_le_mul (show 1000 ≤ 200000*D₀ by linarith only [hd]) u
    (by positivity) (by positivity)
  linarith only [w,mul_le_mul_of_nonneg_left v (pow_nonneg hr.le 45)]

theorem pitch_both (S : Twelve.Scale I r D₀) :
    r ≤ pitch S.leftChain.n ∧ r ≤ pitch S.rightChain.n := by
  obtain ⟨a,b⟩ := counts I
  unfold budget at a b
  change r ≤ pitch (Fintype.card (L (X (Bits I) (Rows I)))-1) ∧
    r ≤ pitch (Fintype.card (R (Y (Bits I) (Rows I)))-1)
  constructor <;> apply pitch_floor S <;> unfold groups <;> omega

theorem rail_margin (C : Chain) {i j : ℕ} {u : ℝ}
    (h : j < i) (b : i ≤ C.n) (hu : u ≤ C.hi j) :
    C.rail j u + pitch C.n/3 < C.rail i u := by
  have v : j < C.n := h.trans_le b
  have g : 2*pitch C.n/5 ≤ mid j-u := by
    unfold mid
    unfold Chain.hi at hu
    linarith only [pitch_anti v.le,C.small,hu,C.width]
  have t := mul_le_mul (C.regular _ v).1.le g (by have := pitch_pos C.n; positivity)
    (C.step_pos v).le
  have e : C.rail j u + pitch C.n/3 < C.rail (j+1) u := by
    linarith only [C.rail_step j u,t,pitch_pos C.n]
  rcases eq_or_lt_of_le (show j+1 ≤ i from h) with eq |lt
  · rw [← eq]; exact e
  have w : u ≤ C.hi (j+1) := hu.trans
    (add_le_add_left (center_strict.monotone (Nat.le_succ _)) _)
  exact e.trans (C.later lt b w)

theorem line_eq (C : Chain) (i : ℕ) (y : ℝ) (w : C.w = r^40) :
    line (C.I i) (DividerSpine.slope C.I i / GuardChord.reach r) y =
      C.rail i (-y*C.w) := by
  rw [w]
  unfold GuardChord.reach line Chain.rail
  rw [div_div_eq_mul_div,div_one]
  ring

theorem transverse {C : Chain} {u : ℝ} {j : ℕ} (w : C.w = r^40)
    (h : -(1/r^40)*DividerSpine.center j-1/2 ≤ u) :
    -u*C.w ≤ C.hi j := by
  have g := mul_le_mul_of_nonneg_right h C.width.le
  have e : 1/r^40*C.w = 1 := by rw [← w]; exact C.T_mul
  unfold Chain.hi
  linarith only [congrArg (· * DividerSpine.center j) e,g]

structure Mounted (R : Rail r) (C : Chain) (i : ℕ) : Prop where
  width : C.w = r^40
  valid : i ≤ C.n
  atCenter : R.u = DividerSpine.center i
  base : R.I = C.I i
  slope : R.A = DividerSpine.slope C.I i / GuardChord.reach r

theorem mountedL (Z : Scheme I) (S : Twelve.Scale I r D₀) (l : Row I) :
    Mounted ((Z.board S).row l) S.leftChain (Z.rowNum l-1) :=
  ⟨rfl,Nat.sub_le_sub_right (place_le _ _) _,rfl,rfl,rfl⟩

theorem mountedR (Z : Scheme I) (S : Twelve.Scale I r D₀) (k : Col I) :
    Mounted ((Z.board S).col k) S.rightChain (Z.colNum k-1) :=
  ⟨rfl,Nat.sub_le_sub_right (place_le _ _) _,rfl,rfl,rfl⟩

theorem separate {i j : ℕ} {A B : Rail r} {C : Chain} {u v : ℝ}
    {a b : SaddlePolygon.Point}
    (h : j < i) (ma : Mounted A C i) (mb : Mounted B C j) (pitch_ok : r ≤ pitch C.n)
    (ha : Sound d A) (hb : Sound d B) (pa : a ∈ Panel A) (pb : b ∈ Panel B)
    (lo : -(r^10) ≤ 2*u) (ord : 2*|v| ≤ r^10 ∨ u = flat d A)
    (y : d.Y (move d A u a) = d.Y (move d B v b)) :
    r/4 < d.X (move d A u a) - d.X (move d B v b) := by
  have K := Bridge.scale ha.toSmall
  have hT : 0 < 1/r^40 := by linarith only [K.tall,K.big]
  have lt : center A ≤ center B := by
    rw [center,center,ma.atCenter,mb.atCenter]
    exact mul_le_mul_of_nonpos_left (center_strict.monotone h.le) (neg_nonpos.mpr hT.le)
  have bt : center B ≤ -(1/r^40) := by
    unfold center
    simpa using mul_le_mul_of_nonpos_left B.lo (neg_nonpos.mpr hT.le)
  have w := ha.projection pa u
  have e := (ha.kinematics a u).1
  have f := (hb.kinematics b v).1
  rw [y] at w e
  obtain ⟨hY,ai,bi,aj,bj,eq⟩ := heights_ordered w (hb.projection pb v)
    (by linarith only [K.big]) (by linarith only [K.big,K.tall]) lt bt
    (by linarith only [K.small,K.err]) K.err K.weight
  obtain ⟨low,up,cmp⟩ := factor_order K.kpos.le (by linarith only [K.tiny,K.kpos])
    ha.norm.1 ha.norm.2 hb.norm.1 ha.rate_bound (ha.error u) (hb.error v) lo ord
  have loss := gap_loss ai bi aj bj K.kpos.le K.err eq low up cmp
  rw [ma.base,ma.slope,line_eq C i _ ma.width] at e
  rw [mb.base,mb.slope,line_eq C j _ mb.width] at f
  rw [center,mb.atCenter] at hY
  have margin := rail_margin C h ma.valid (transverse mb.width hY)
  have kr : 200*r^10*(1/r^3) = 200*r^7 := by have := ha.pos; field_simp
  rw [kr] at loss
  linarith only [pitch_ok,margin,loss,e,f,ha.drop 6 1,ha.drop 7 1,ha.pos]

#print axioms separate

end FreeNet.Distributed.Twelve.Front
