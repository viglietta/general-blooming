import StripSourceNear
import StripChart

noncomputable section
namespace SaddleMount.Strip.Source
open FreeNet.Distributed.DividerSpine EffectivePlane ExplicitNormal FreeNet.BitGrid

variable {C : Chain} {s : ℝ} {k B : ℕ} {a : Plane} {x y : R}

theorem err_close {r : ℝ} (p : 0 ≤ r) (e : err x y ≤ r^2) : close r x y := by
  unfold err at e
  unfold close
  generalize x-y = z at e ⊢
  simp only [len,inner] at e
  simp only [box,abs_le]
  constructor
  · constructor <;> nlinarith only [p,e,sq_nonneg z.2.1,sq_nonneg z.2.2]
  constructor
  · constructor <;> nlinarith only [p,e,sq_nonneg z.1,sq_nonneg z.2.2]
  constructor <;> nlinarith only [p,e,sq_nonneg z.1,sq_nonneg z.2.1]

def support (s : ℝ) := (Real.sqrt (len (Z s)))⁻¹ • Z s

theorem support_unit (s : ℝ) : len (support s) = 1 := by
  have h := plane_pos s
  rw [support,len_smul,inv_pow,Real.sq_sqrt h.le,inv_mul_cancel₀ h.ne']

theorem support_perp (C : Chain) (s : ℝ) (right : Bool) :
    inner (support s) (dir C s right) = 0 := by
  have e (x y : R) (r : ℝ) : inner (r • x) y = r * inner y x := by
    simp [inner]; ring
  rw [support,e,(direction C s right).2,mul_zero]

theorem offset_limit (h : Pair.Small s) (w : C.w = s^40) :
    1/s^3 ≤ C.T := by
  rw [Chain.T,w]
  exact one_div_le_one_div_of_le (pow_pos h.pos _) (h.mono (by decide))

def corner (C : Chain) (s : ℝ) (right : Bool) : R :=
  let x := -(4/5)*C.T
  let y := -(9/10)*C.T
  if right then (y,x,1/s^3+s^10*(y-x)) else (x,y,1/s^3+s^10*(x-y))

theorem corner_bound (h : Pair.Small s) (w : C.w = s^40) (right : Bool) :
    box (3*C.T) (corner C s right) := by
  have t := C.T_pos
  have f (x y : ℝ) (a : |x| ≤ C.T) (b : |y| ≤ C.T) :
      box (3*C.T) (x,y,1/s^3+s^10*(x-y)) := by
    have e := (abs_sub _ _).trans (add_le_add a b)
    have z := mul_le_mul_of_nonneg_left e (pow_pos h.pos 10).le
    have p : s^10 ≤ 1 := by simpa using h.mono (i:=10) (j:=0) (by decide)
    refine ⟨by dsimp; linarith,by dsimp; linarith,?_⟩
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (pow_pos h.pos 10),abs_of_pos (one_div_pos.mpr (pow_pos h.pos 3))]
    linarith only [z,offset_limit h w,mul_le_mul_of_nonneg_right p t.le]
  have X : |-(4/5)*C.T| ≤ C.T := by rw [abs_le]; constructor <;> linarith
  have Y : |-(9/10)*C.T| ≤ C.T := by rw [abs_le]; constructor <;> linarith
  cases right
  · exact f _ _ X Y
  · exact f _ _ Y X

theorem corner_eq (C : Chain) (s : ℝ) (right : Bool) :
    inner (corner C s right) (dir C s right) = intercept C s right := by
  have n : inner (corner C s right) (Z s) = 1/s^3 := by
    cases right <;> simp [inner,corner,Z] <;> ring
  have d : inner (corner C s right) (H C right) + (C.finish-C.rise*C.last) = 0 := by
    have v : inner (corner C s right) (H C right) = 4/5*C.T + 9/10*C.rise := by
      have := C.T_pos
      cases right <;> simp [inner,corner,H,slope] <;> field_simp; ring
    linarith only [v,C.rise_mul]
  have f (x y z : R) (a b : ℝ) : inner x (a • (y - b • z)) =
      a*(inner x y - b*inner x z) := by simp [inner]; ring
  rw [dir,tangentLine,f,n,show inner (corner C s right) (H C right) =
    -(C.finish-C.rise*C.last) by linarith only [d],intercept]
  ring

theorem intercept_limit (h : Pair.Small s) (w : C.w = s^40) (big : C.T ≤ 2^k)
    (right : Bool) : |intercept C s right| ≤ 2^(k+4) := by
  have e : err (dir C s right) 0 ≤ 1^2 := by rw [err,sub_zero,(direction C s right).1,one_pow]
  have d := err_close (by norm_num : (0:ℝ) ≤ 1) e
  rw [close,sub_zero] at d
  have q := box_inner (corner_bound h w right) d
  rw [corner_eq] at q
  rw [pow_add]
  linarith only [q,big,C.T_pos]

theorem axis_bound (a : Plane) (ha : Bound B a.1) : Bound (10*B+20) (U a) := by
  have v : Bound 0 vertical := by
    simp only [vertical,Bound,Rat.cast_one,Rat.cast_zero]
    exact ⟨Height.zero,Height.zero,Height.one⟩
  have e : Bound 0 (1,0,0) := by
    simp only [Bound,Rat.cast_one,Rat.cast_zero]
    exact ⟨Height.one,Height.zero,Height.zero⟩
  have m := ha.sub v
  have t : Height (9*B+14) ((2 * dot ((1,0,0):V) (a.1-vertical) /
      dot (a.1-vertical) (a.1-vertical) : ℚ) : ℝ) := by
    push_cast
    exact ((Height.two.mul (e.inner m)).div (m.inner m)).mono (by omega)
  exact (e.sub (m.smul t)).mono (by omega)

def normalBits (k : ℕ) := 2*k+12
def stripBits (B k : ℕ) := 336*(10*B+20+normalBits k+4)+136

theorem fine_accuracy (big : C.T ≤ 2^k) :
    EffectivePlane.step (normalBits k) ≤ tolerance k / (4096*C.T) := by
  have := C.T_pos
  rw [EffectivePlane.step,normalBits,tolerance,pow_add,mul_comm 2 k,pow_mul,div_le_div_iff₀
    (by positivity) (by positivity)]
  field_simp
  linarith only [big]

theorem normal_accuracy (big : C.T ≤ 2^k) :
    EffectivePlane.step (normalBits k) ≤ tolerance k / (256*C.T) :=
  (fine_accuracy big).trans (div_le_div_of_nonneg_left (tol_positive k).le
    (by linarith only [C.T_pos]) (by linarith only [C.T_pos]))

theorem tangent_plane {u : R} {v : ℝ} (hu : len u = 1) (hp : inner (support s) u = 0)
    (hv : |v| ≤ 2^(k+4)) (ha : dot a.1 a.1 = 1) (height : Bound B a.1)
    (e : err (lift a.1) (support s) ≤ EffectivePlane.step (normalBits k+4)^2) :
    ∃ n : Plane, dot n.1 n.1 = 1 ∧ dot n.1 a.1 = 0 ∧
      (close (EffectivePlane.step (normalBits k)) (lift n.1) u ∧
        |(n.2:ℝ) - v| ≤ EffectivePlane.step (normalBits k)) ∧ planeBound (stripBits B k) n := by
  let b := normalBits k
  obtain ⟨x,hx,ex⟩ := approximate hu (b+4)
  have g := guard_bits b
  have ax := axis ha
  have rel : err (lift a.1) (support s) ≤ EffectivePlane.step (b+4)^2 * len (lift a.1) := by
    rw [lift_len,ha,Rat.cast_one,mul_one]
    exact e
  have p := transmitted_error ax.1 (unit_ne ha) ((dot_comm _ _).trans ax.2.2.2.1)
    hu hp rel ex (by linarith only [g.1])
  obtain ⟨c,hc,ec⟩ := dyadic (normalBits k) (k+4) hv
  refine ⟨(transmit (U a) a.1 x,c),p.1,(dot_comm _ _).trans p.2.1,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · have bound : err (lift (transmit (U a) a.1 x)) u ≤ EffectivePlane.step b ^ 2 := by
      linarith only [p.2.2,g.2]
    exact err_close (step_pos b).le bound
  · exact (sq_le_sq₀ (abs_nonneg _) (step_pos _).le).mp (by rw [sq_abs]; exact ec)
  · unfold stripBits
    exact ((axis_bound a height).mono (show 10*B+20 ≤ 10*B+20+normalBits k+4 by omega)).transmit
      (height.mono (by omega)) (hx.mono (by unfold b; omega))
  · exact hc.mono (by unfold stripBits normalBits; omega)

theorem tangent_strip (h : Pair.Small s) (w : C.w = s^40) (big : C.T ≤ 2^k)
    (right : Bool) (ha : dot a.1 a.1 = 1) (height : Bound B a.1)
    (e : err (lift a.1) (support s) ≤ EffectivePlane.step (normalBits k+4)^2) :
    ∃ n : Plane, dot n.1 n.1 = 1 ∧ dot n.1 a.1 = 0 ∧
      lineClose C s right (tolerance k) n ∧ planeBound (stripBits B k) n := by
  obtain ⟨n,hn,ht,⟨hn₁,hn₂⟩,hB⟩ := tangent_plane (direction C s right).1
    (support_perp C s right) (intercept_limit h w big right) ha height e
  refine ⟨n,hn,ht,⟨box_mono hn₁ (normal_accuracy big),hn₂.trans ?_⟩,hB⟩
  apply (normal_accuracy big).trans
  exact div_le_div_of_nonneg_left (tol_positive k).le (by norm_num) (by linarith only [C.T_gt])

#print axioms tangent_strip
end SaddleMount.Strip.Source
end
