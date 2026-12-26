import RadicalApprox

noncomputable section
namespace PairedInteger.Radical
open Complexity (Word)
open ConvexUnfolding FreeNet.BitGrid
open SaddleMount.EffectivePlane SaddleMount.TrianglePair.Approx.Quant
open FiniteDrawing.Compile.Serial (Computes)
variable {X : Type} {s : X → Word} {f g : X → ℝ}


theorem root_bound {x y : ℝ} (h : y ≤ x) :
    (Real.sqrt x-Real.sqrt y)^2 ≤ x-y := by
  rcases le_total 0 x with p|p
  · have w := Real.sq_sqrt p
    rcases le_total 0 y with q|q
    · have r := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg y)
      nlinarith only [w,r,Real.sq_sqrt q]
    · rw [Real.sqrt_eq_zero_of_nonpos q,sub_zero,w]
      linarith only [q]
  rw [Real.sqrt_eq_zero_of_nonpos p,Real.sqrt_eq_zero_of_nonpos (h.trans p),sub_zero]
  simpa using sub_nonneg.mpr h

theorem root_error {x y : ℝ} {n : ℕ} (e : |x-y| ≤ step (n+n)) :
    |Real.sqrt x-Real.sqrt y| ≤ step n := by
  apply le_of_sq_le_sq _ (step_pos n).le
  rw [sq_abs,sq (step n),←step_split]
  apply le_trans _ e
  rcases le_total x y with h|h
  · rw [abs_sub_comm,sub_sq_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    exact root_bound h
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  exact root_bound h

def bisected (q : ℚ) (m n : ℕ) :=
  if q < 0 then 0 else Bisect.root (q / (2^m)^2) (n+m) * 2^m

theorem bisected_error {q : ℚ} {m : ℕ} (n : ℕ) (h : |(q:ℝ)| ≤ 2^m) :
    |(bisected q m n:ℝ) - Real.sqrt (q:ℝ)| ≤ step n := by
  unfold bisected
  split
  · rename_i a
    have l : (q:ℝ) < 0 := by exact_mod_cast a
    rw [Real.sqrt_eq_zero_of_nonpos l.le,Rat.cast_zero,sub_zero,abs_zero]
    exact (step_pos _).le
  rename_i a
  have w : 0 ≤ (q:ℝ) := by exact_mod_cast not_lt.mp a
  have t : 0 < (2:ℝ)^m := by positivity
  have e : Real.sqrt (q:ℝ) ≤ 2^m := (Real.sqrt_le_iff).mpr
    ⟨t.le,((le_abs_self _).trans h).trans
      (by nlinarith only [one_le_pow₀ (n:=m) (by norm_num : (1:ℝ) ≤ 2)])⟩
  obtain ⟨u,v⟩ := Bisect.bounds (x:=Real.sqrt (q:ℝ)/2^m) (q:=q/(2^m)^2)
    (by positivity) ((div_le_one t).mpr e) (by rw [div_pow,Real.sq_sqrt w];push_cast;rfl) (n+m)
  rw [div_le_iff₀ t,add_mul,rescale] at v
  rw [Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,abs_of_nonpos (sub_nonpos.mpr ((le_div_iff₀ t).mp u))]
  linarith only [v]

theorem Approx.sqrt (u : Approx s f) : Approx s (fun i => Real.sqrt (f i)) := by
  intro n k
  have j := k.add (Tally.const s 1)
  obtain ⟨a,p,e⟩ := u (j.add j)
  have b := Tally.length p
  have t := b.binaryPower
  have q : Q s (fun i => bisected (a i) (qcode (a i)).length (n i+1)) :=
    Q.ite (p.lt (Q.const s 0)) (Q.const s 0) (((p.div (t.pow 2)).bisect (j.add b)).mul t)
  refine ⟨_,q,fun i => ?_⟩
  have y := bisected_error (q:=a i) (n i+1) (abs_height (q_height (x:=a i) le_rfl))
  have h := root_error (n:=n i+1) (e i)
  have z := (abs_sub_le _ _ _).trans (add_le_add y h)
  rwa [halve,add_halves] at z

#print axioms Approx.sqrt
end PairedInteger.Radical
end
