import StripSourceRim
import DividerSpineLift
import StripJoint

noncomputable section
namespace SaddleMount.Strip.Source
open FreeNet.Distributed.DividerSpine EffectivePlane

def slope (C : Chain) := C.rise / C.T
def Z (s : ℝ) : R := (-s^10,s^10,1)
def H (C : Chain) (right : Bool) : R :=
  if right then (-slope C,-1,0) else (-1,-slope C,0)
def along (C : Chain) (s : ℝ) (right : Bool) :=
  inner (H C right) (Z s) / len (Z s)
def tangentLine (C : Chain) (s : ℝ) (right : Bool) :=
  H C right - along C s right • Z s
def size (C : Chain) (s : ℝ) (right : Bool) :=
  Real.sqrt (len (tangentLine C s right))
def dir (C : Chain) (s : ℝ) (right : Bool) :=
  (size C s right)⁻¹ • tangentLine C s right
def signed (C : Chain) (s : ℝ) (right : Bool) (x : R) :=
  (inner x (tangentLine C s right) + (C.finish - C.rise*C.last)
    + along C s right * (1/s^3)) / size C s right

variable (C : Chain) (s : ℝ) (right : Bool)

theorem slope_range : 7 < slope C ∧ slope C < 9 := by
  rw [slope,lt_div_iff₀ C.T_pos,div_lt_iff₀ C.T_pos]
  exact ⟨C.rise_bound,C.rise_upper⟩

theorem plane_pos : 0 < len (Z s) := by
  simp [len,inner,Z]
  nlinarith only [sq_nonneg (s^10)]

theorem line_tangent : inner (tangentLine C s right) (Z s) = 0 := by
  have h (u v : R) (r : ℝ) : inner (u - r • v) v = inner u v - r * len v := by
    simp [inner,len]; ring
  rw [tangentLine,h,along,div_mul_cancel₀ _ (plane_pos s).ne',sub_self]

theorem line_size : 0 < size C s right ∧ size C s right < 10 := by
  have low : 0 < len (tangentLine C s right) := by
    let e : R := (-1,-1,0)
    have h : inner (tangentLine C s right) e = 1 + slope C := by
      cases right <;> simp [inner,e,tangentLine,H,Z] <;> ring
    have b (x : R) : inner x e ^ 2 ≤ 2*len x := by
      simp [e,inner,len]
      nlinarith [sq_nonneg (x.1-x.2.1),sq_nonneg x.2.2]
    have q := b (tangentLine C s right)
    rw [h] at q
    linarith only [q,sq_pos_of_pos (show 0 < 1+slope C by linarith [slope_range C])]
  have up : len (tangentLine C s right) ≤ len (H C right) := by
    have id (u v : R) (i : ℝ) :
        len (u - i • v) = len u - 2*i*inner u v + i^2*len v := by
      simp [len,inner]; ring
    have p : along C s right * len (Z s) = inner (H C right) (Z s) :=
      div_mul_cancel₀ _ (plane_pos s).ne'
    rw [tangentLine,id,←p]
    linarith only [mul_nonneg (sq_nonneg (along C s right)) (plane_pos s).le]
  have k : len (H C right) = 1 + slope C ^ 2 := by
    cases right <;> simp [H,inner,len] <;> ring
  have e := Real.sq_sqrt low.le
  refine ⟨Real.sqrt_pos_of_pos low,?_⟩
  unfold size
  nlinarith only [e,k,up,(slope_range C).1,(slope_range C).2]

theorem direction : len (dir C s right) = 1 ∧ inner (dir C s right) (Z s) = 0 := by
  have q : len (tangentLine C s right) = size C s right ^ 2 :=
    (Real.sq_sqrt (nonneg _)).symm
  have p := (line_size C s right).1
  have d (x y : R) (r : ℝ) : inner (r • x) y = r * inner x y := by
    simp [inner]; ring
  rw [dir,len_smul,q,d,line_tangent,mul_zero]
  exact ⟨by field_simp,rfl⟩

variable {C : Chain} {m : ℕ} (A : Cuts C m) (j : Fin m)

def mark (u : ℝ) := SaddleKin.coords (C.onto s (A.cutPoint right j u))

theorem mark_eq (u : ℝ) :
    let z := C.cut (A.mark j) u
    let v := -C.T*u
    mark s right A j u =
      if right then (v,z,1/s^3+s^10*(v-z)) else (z,v,1/s^3+s^10*(z-v)) := by
  cases right <;> simp [mark,SaddleKin.coords,Chain.onto,Cuts.cutPoint,C.crossAt_mul]

theorem mark_plane (u : ℝ) : inner (mark s right A j u) (Z s) = 1/s^3 := by
  rw [mark_eq]
  cases right <;> simp [inner,Z] <;> ring

theorem mark_signed (u : ℝ) :
    signed C s right (mark s right A j u) =
      (C.rim u-C.cut (A.mark j) u) / size C s right := by
  have e (x y z : R) (r : ℝ) : inner x (y - r • z) = inner x y - r * inner x z := by
    simp [inner]; ring
  have h : inner (mark s right A j u) (H C right) =
      -C.cut (A.mark j) u + C.rise * u := by
    rw [mark_eq]
    have h := C.T_pos
    cases right <;> simp [inner,H,slope] <;> field_simp
    ring
  rw [signed,tangentLine,e,h,mark_plane,Chain.rim]
  ring

def atOffset (δ : ℝ) := mark s right A j (C.exit (A.mark j)+C.w*δ)

theorem margin {δ : ℝ} (pos : 0 < δ) :
    signed C s right (atOffset s right A j (-δ)) < -7*δ/10 ∧
    7*δ/10 < signed C s right (atOffset s right A j δ) := by
  obtain ⟨q₁,q₂⟩ := C.bracket_gap (A.within j) pos
  obtain ⟨p,h⟩ := line_size C s right
  rw [atOffset,atOffset,mul_neg,←sub_eq_add_neg,mark_signed,mark_signed,
    div_lt_iff₀ p,lt_div_iff₀ p]
  constructor <;> linarith only [q₁,q₂,mul_lt_mul_of_pos_left h pos]

#print axioms direction
#print axioms mark_signed
#print axioms margin
end SaddleMount.Strip.Source
end
