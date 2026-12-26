import StripSourceScale
import DividerSpineMount

noncomputable section
namespace SaddleMount.Strip.Source
open FreeNet.Distributed.DividerSpine EffectivePlane
open EffectivePlane (residual)

def box (M : ℝ) (x : R) : Prop :=
  |x.1| ≤ M ∧ |x.2.1| ≤ M ∧ |x.2.2| ≤ M

def close (δ : ℝ) (x y : R) := box δ (x-y)

def intercept (C : Chain) (s : ℝ) (right : Bool) :=
  -((C.finish - C.rise*C.last) + along C s right * (1/s^3))/size C s right

def lineClose (C : Chain) (s : ℝ) (right : Bool) (δ : ℝ) (n : Plane) :=
  close (δ/(256*C.T)) (lift n.1) (dir C s right) ∧
    |(n.2:ℝ) - intercept C s right| ≤ δ/16

variable {C : Chain} {s : ℝ} {right : Bool} {m : ℕ} {δ : ℝ} {x y : R}

theorem signed_eq (C : Chain) (s : ℝ) (right : Bool) (x : R) :
    signed C s right x = inner x (dir C s right) - intercept C s right := by
  simp [signed,dir,inner,intercept]
  ring

theorem box_close {M : ℝ} (y0 : box M y) (h : close δ x y) : box (M+δ) x := by
  have f {p q : ℝ} (lo : |q| ≤ M) (hi : |p-q| ≤ δ) : |p| ≤ M+δ := by
    simpa only [add_sub_cancel] using (abs_add_le q (p-q)).trans (add_le_add lo hi)
  exact ⟨f y0.1 h.1,f y0.2.1 h.2.1,f y0.2.2 h.2.2⟩

theorem box_mono {a b : ℝ} (e : box a x) (h : a ≤ b) : box b x :=
  ⟨e.1.trans h,e.2.1.trans h,e.2.2.trans h⟩

theorem box_inner {M N : ℝ} (p : box M x) (q : box N y) :
    |inner x y| ≤ 3*M*N := by
  have h := (abs_nonneg _).trans p.1
  have f {u v : ℝ} (a : |u| ≤ M) (b : |v| ≤ N) : |u*v| ≤ M*N :=
    (abs_mul _ _).trans_le (mul_le_mul a b (abs_nonneg _) h)
  exact (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add (f p.1 q.1) (f p.2.1 q.2.1)))
      (f p.2.2 q.2.2)).trans (le_of_eq (by ring)))

theorem unit_box {n : Plane} (hn : ExplicitNormal.dot n.1 n.1 = 1) : box 1 (lift n.1) := by
  have h : len (lift n.1) = 1 := by rw [lift_len,hn,Rat.cast_one]
  generalize lift n.1 = z at h ⊢
  simp only [len,inner] at h
  simp only [box,abs_le]
  constructor
  · constructor <;> nlinarith only [h,sq_nonneg z.2.1,sq_nonneg z.2.2]
  constructor
  · constructor <;> nlinarith only [h,sq_nonneg z.1,sq_nonneg z.2.2]
  constructor <;> nlinarith only [h,sq_nonneg z.1,sq_nonneg z.2.1]

theorem mark_box (H : Pair.Small s) (w : C.w = s^40) (right : Bool)
    (A : Cuts C m) (j : Fin m) {u : ℝ} (hu : mid (A.mark j) < u) (hv : u < C.last) :
    box (5*C.T) (mark s right A j u) := by
  have lower : 1 < u := (mid_bounds _).1.trans hu
  have upper : u < 2 := by linarith only [hv,C.last_bounds]
  have q := C.cut_box (A.within j) (by linarith only [lower] : -2 ≤ u) upper.le
  have T := C.T_pos
  have h₁ : |C.cut (A.mark j) u| ≤ 2*C.T := by
    rw [abs_le]
    constructor <;> linarith only [q,T]
  have h₂ : |-C.T*u| ≤ 2*C.T := by
    rw [abs_le]
    constructor <;> linarith only [T,mul_lt_mul_of_pos_left lower T,mul_lt_mul_of_pos_left upper T]
  have t : 1/s^3 ≤ C.T := by
    rw [Chain.T,w]
    exact one_div_le_one_div_of_le (pow_pos H.pos _) (H.mono (by decide))
  have f (x y : ℝ) (a : |x| ≤ 2*C.T) (b : |y| ≤ 2*C.T) :
      box (5*C.T) (x,y,1/s^3+s^10*(x-y)) := by
    have e := (abs_sub _ _).trans (add_le_add a b)
    have z := mul_le_mul_of_nonneg_left e (pow_pos H.pos 10).le
    have p : s^10 ≤ 1 := by simpa using H.mono (i:=10) (j:=0) (by decide)
    refine ⟨by dsimp; linarith,by dsimp; linarith,?_⟩
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (pow_pos H.pos 10),abs_of_pos (one_div_pos.mpr (pow_pos H.pos 3))]
    linarith only [z,t,mul_le_mul_of_nonneg_right p T.le]
  rw [mark_eq]
  cases right
  · exact f _ _ h₁ h₂
  · exact f _ _ h₂ h₁

theorem offset_box (H : Pair.Small s) (w : C.w = s^40) (right : Bool)
    (A : Cuts C m) (j : Fin m) (small : |δ| ≤ C.w) :
    box (5*C.T) (atOffset s right A j δ) := by
  have a := mul_le_mul_of_nonneg_left (abs_le.mp small).1 C.width.le
  have b := mul_le_mul_of_nonneg_left (abs_le.mp small).2 C.width.le
  apply mark_box H w right A j <;> linarith only [a,b,C.exit_room (A.within j),sq_nonneg C.w]

theorem transfer {n : Plane} (hn : ExplicitNormal.dot n.1 n.1 = 1)
    (p : box (5*C.T) y) (e : close (δ/16) x y) (g : lineClose C s right δ n) :
    |residual n x - signed C s right y| ≤ δ/3 := by
  have d := box_inner e (unit_box hn)
  have b := box_inner p g.1
  have h : 3*(5*C.T)*(δ/(256*C.T)) = 15*δ/256 := by
    have := C.T_pos
    field_simp
    ring
  rw [h] at b
  have eq : residual n x - signed C s right y =
      inner (x-y) (lift n.1) + inner y (lift n.1-dir C s right) -
      ((n.2:ℝ)-intercept C s right) := by
    rw [signed_eq]
    simp [EffectivePlane.residual,inner]; ring
  rw [eq]
  apply (abs_sub _ _).trans
  apply (add_le_add ((abs_add_le _ _).trans (add_le_add d b)) g.2).trans
  linarith only [(abs_nonneg _).trans g.2]

#print axioms offset_box
#print axioms transfer
end SaddleMount.Strip.Source
end
