import QuantBisection
import QuantTree
import RatComputePair

namespace SaddleMount.TrianglePair.Approx.Quant
open ExplicitNormal EffectivePlane FreeNet.BitGrid PairedInteger

def component (x L : ℚ) (k : ℕ) : ℚ :=
  let v := Bisect.root (x^2/L) k
  if x < 0 then -v else v

def quantize (p : V) (k : ℕ) : V :=
  let L := dot p p
  (component p.1 L k,component p.2.1 L k,component p.2.2 L k)

def axis (a b t : V) (k : ℕ) := quantize (cross (a-t) (b-t)) k

def proposal (a b c d x y : V) (k : ℕ) : Request :=
  ⟨axis a b x k,axis a c x k,axis b d x k,axis c d y k,axis c x y k,axis d x y k⟩

theorem component_small (x L : ℚ) (k : ℕ) : Height k (component x L k:ℝ) := by
  have h := Bisect.root_small (x^2/L) k
  simp only [component]
  split
  · rw [Rat.cast_neg]
    exact h.neg
  exact h

theorem quantize_small (p : V) (k : ℕ) : Bound k (quantize p k) :=
  ⟨component_small _ _ _,component_small _ _ _,component_small _ _ _⟩

theorem proposal_small (a b c d x y : V) (k : ℕ) : (proposal a b c d x y k).Small k :=
  ⟨quantize_small _ _,quantize_small _ _,quantize_small _ _,quantize_small _ _,
    quantize_small _ _,quantize_small _ _⟩

theorem component_error {s : ℝ} {L x : ℚ} (k : ℕ)
    (hs : 0 ≤ s) (hL : s^2 * (L:ℝ) = 1) (hx : (s*(x:ℝ))^2 ≤ 1) :
    ((component x L k:ℝ)-s*(x:ℝ))^2 ≤ step k^2 := by
  have nz : (L:ℝ) ≠ 0 := by intro h; simp [h] at hL
  have z : (s*(x:ℝ))^2 = ((x^2/L:ℚ):ℝ) := by
    rw [Rat.cast_div,Rat.cast_pow,eq_div_iff nz,mul_pow,mul_right_comm,hL,one_mul]
  have e : |s*(x:ℝ)| ≤ 1 := by
    have e₁ : (s*(x:ℝ))^2 ≤ (1:ℝ)^2 := by simpa using hx
    simpa using sq_le_sq.mp e₁
  have bound := Bisect.error (q:=x^2/L) (abs_nonneg _) e ((sq_abs _).trans z) k
  simp only [component]
  split
  · rename_i h
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hs (by exact_mod_cast h.le))] at bound
    rw [Rat.cast_neg]
    linarith only [bound]
  · rename_i h
    rw [abs_of_nonneg (mul_nonneg hs (by exact_mod_cast le_of_not_gt h))] at bound
    exact bound

theorem quantize_error {p : V} {s : ℝ} (k : ℕ) (hs : 0 ≤ s) (h : len (s • lift p) = 1) :
    err (lift (quantize p k)) (s • lift p) ≤ 3 * step k^2 := by
  have t := h
  rw [len_smul,lift_len] at t
  simp only [len,inner,lift,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at h
  have x := component_error (x:=p.1) k hs t
    (by linarith only [h,sq_nonneg (s*(p.2.1:ℝ)),sq_nonneg (s*(p.2.2:ℝ))])
  have y := component_error (x:=p.2.1) k hs t
    (by linarith only [h,sq_nonneg (s*(p.1:ℝ)),sq_nonneg (s*(p.2.2:ℝ))])
  have z := component_error (x:=p.2.2) k hs t
    (by linarith only [h,sq_nonneg (s*(p.1:ℝ)),sq_nonneg (s*(p.2.1:ℝ))])
  simp only [err,len,inner,lift,quantize,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    Prod.fst_sub,Prod.snd_sub]
  linarith only [x,y,z]

noncomputable def direction (x : R) := (Real.sqrt (len x))⁻¹ • x

theorem direction_unit {x : R} (h : x ≠ 0) : len (direction x) = 1 := by
  obtain ⟨s,_,u⟩ := scale_unit h
  rw [len_smul] at u
  have nz : len x ≠ 0 := by intro e; simp [e] at u
  rw [direction,len_smul,inv_pow,Real.sq_sqrt (nonneg x),inv_mul_cancel₀ nz]

theorem axis_error {a b x : V} (k : ℕ) (ne : crossR (lift a-lift x) (lift b-lift x) ≠ 0) :
    err (lift (axis a b x k)) (direction (crossR (lift a-lift x) (lift b-lift x))) ≤
      3 * step k^2 := by
  rw [←lift_sub,←lift_sub,←lift_crossR] at ne ⊢
  exact quantize_error k (by positivity) (direction_unit ne)

end SaddleMount.TrianglePair.Approx.Quant

namespace PairedInteger
open Complexity SaddleMount ExplicitNormal EffectivePlane TrianglePair Approx.Quant

variable {X : Type} {s : X → Word} {k : X → ℕ} {x L : X → ℚ}
  {a b c d p q : X → V}

theorem Q.component (f : Q s x) (g : Q s L) (h : Tally s k) :
    Q s (fun i => component (x i) (L i) (k i)) :=
  let z := ((f.pow 2).div g).bisect h
  Q.ite (f.lt (Q.const s 0)) z.neg z

theorem VecQ.quantize (f : VecQ s p) (h : Tally s k) :
    VecQ s (fun i => quantize (p i) (k i)) :=
  let g := f.dot f
  VecQ.mk (f.x.component g h) (f.y.component g h) (f.z.component g h)

theorem VecQ.axis (f : VecQ s a) (g : VecQ s b) (u : VecQ s p) (h : Tally s k) :
    VecQ s (fun i => axis (a i) (b i) (p i) (k i)) :=
  ((f.sub u).cross (g.sub u)).quantize h

theorem RequestQ.proposal (fa : VecQ s a) (fb : VecQ s b) (fc : VecQ s c) (fd : VecQ s d)
    (fp : VecQ s p) (fq : VecQ s q) (h : Tally s k) :
    RequestQ s (fun i => proposal (a i) (b i) (c i) (d i) (p i) (q i) (k i)) :=
  RequestQ.mk (fa.axis fb fp h) (fa.axis fc fp h) (fb.axis fd fp h)
    (fc.axis fd fq h) (fc.axis fp fq h) (fd.axis fp fq h)

#print axioms Approx.Quant.axis_error
#print axioms RequestQ.proposal
end PairedInteger
