import StripChart

noncomputable section
namespace SaddleMount.Strip
open ExplicitNormal EffectivePlane
open EffectivePlane (residual)

variable {a b c : Plane}

def ratio (a b c : Plane) := gap (through a b (1/2)) / denom (through a b (1/2)) c

theorem ratio_pos (ha : dot a.1 a.1 = 1) (hb : dot b.1 b.1 = 1) (ne : a.1 ≠ -b.1)
    (hc : dot c.1 c.1 = 1) : 0 < ratio a b c :=
  div_pos (midpoint ha hb ne).1 (denom_pos (midpoint ha hb ne).1 hc)

theorem child_equation (ha : dot a.1 a.1 = 1) (hb : dot b.1 b.1 = 1) (ne : a.1 ≠ -b.1)
    (hc : dot c.1 c.1 = 1) :
    child a b c = ratio a b c • c - ((1 + ratio a b c)/2) • (a-b) := by
  let z := through a b (1/2)
  have hz : 0 < gap z := (midpoint ha hb ne).1
  have hd := denom_pos hz hc
  have e : denom z c • child a b c = gap z • c - (denom z c + gap z) • z := by
    rw [child,smul_neg,scale_move hz hc,neg_smul]
    abel
  rw [← inv_smul_smul₀ hd.ne' (child a b c),e,smul_sub,smul_smul,smul_smul]
  have h : (denom z c)⁻¹ * gap z = ratio a b c := (div_eq_inv_mul _ _).symm
  rw [h,show (denom z c)⁻¹ * (denom z c + gap z) = 1 + ratio a b c by
    rw [mul_add,inv_mul_cancel₀ hd.ne',h]]
  unfold z through
  rw [smul_smul,mul_one_div]

theorem child_determinants (ha : dot a.1 a.1 = 1) (hb : dot b.1 b.1 = 1) (ne : a.1 ≠ -b.1)
    (hc : dot c.1 c.1 = 1) :
    let d := child a b c
    let u := ratio a b c
    det a b d = u * det a b c ∧
    det a c d = -((1+u)/2) * det a b c ∧
    det b c d = -((1+u)/2) * det a b c := by
  rw [child_equation ha hb ne hc]
  simp only [det,Prod.smul_fst,Prod.fst_sub,cross,dot]
  refine ⟨?_,?_,?_⟩ <;> simp <;> ring

theorem child_nonflat (ha : dot a.1 a.1 = 1) (hb : dot b.1 b.1 = 1) (ne : a.1 ≠ -b.1)
    (hc : dot c.1 c.1 = 1) (h : det a b c ≠ 0) :
    let d := child a b c
    det a b d ≠ 0 ∧ det a c d ≠ 0 ∧ det b c d ≠ 0 := by
  have pos := ratio_pos ha hb ne hc
  have g : -((1+ratio a b c)/2) ≠ 0 := by linarith
  obtain ⟨e,f,i⟩ := child_determinants ha hb ne hc
  exact ⟨e.trans_ne (mul_ne_zero pos.ne' h),f.trans_ne (mul_ne_zero g h),
    i.trans_ne (mul_ne_zero g h)⟩

theorem child_residual (ha : dot a.1 a.1 = 1) (hb : dot b.1 b.1 = 1) (ne : a.1 ≠ -b.1)
    (hc : dot c.1 c.1 = 1) (x : R) :
    let u := (ratio a b c:ℝ)
    residual (child a b c) x =
      u * residual c x - ((1+u)/2) * (residual a x - residual b x) := by
  rw [child_equation ha hb ne hc]
  simp [EffectivePlane.residual,lift,inner]
  ring

theorem miter (ha : dot a.1 a.1 = 1) (hb : dot b.1 b.1 = 1) (ne : a.1 ≠ -b.1)
    (hc : dot c.1 c.1 = 1) {x : R} (h : residual a x = residual b x) :
    let d := child a b c
    (residual d x ≤ 0 ↔ residual c x ≤ 0) ∧
    (residual d x = 0 ↔ residual c x = 0) ∧
    (residual d x < 0 ↔ residual c x < 0) := by
  have t : (0:ℝ) < ratio a b c := by exact_mod_cast ratio_pos ha hb ne hc
  have e := child_residual ha hb ne hc x
  simp only [h,sub_self,mul_zero,sub_zero] at e
  simp only [e,mul_eq_zero,t.ne',false_or]
  exact ⟨by simpa using (mul_le_mul_iff_of_pos_left t (b:=residual c x) (c:=0)),
    by simpa using (mul_lt_mul_iff_of_pos_left t (b:=residual c x) (c:=0))⟩

theorem combined (ha : dot a.1 a.1 = 1) (hb : dot b.1 b.1 = 1) (ne : a.1 ≠ -b.1)
    (hc : dot c.1 c.1 = 1) (x : R) :
    let d := child a b c
    (residual c x ≤ 0 ∧ residual d x ≤ 0) ↔
      ((residual b x ≤ residual a x ∧ residual c x ≤ 0) ∨
        (residual a x ≤ residual b x ∧ residual d x ≤ 0)) := by
  have t : (0:ℝ) < ratio a b c := by exact_mod_cast ratio_pos ha hb ne hc
  have z := half_pos (show 0 < 1+(ratio a b c:ℝ) by positivity)
  have e := child_residual ha hb ne hc x
  constructor
  · rintro ⟨p,q⟩
    exact (le_total (residual b x) (residual a x)).imp (fun l => ⟨l,p⟩) (fun l => ⟨l,q⟩)
  rintro (⟨k,p⟩|⟨k,q⟩)
  · exact ⟨p,e.trans_le (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos t.le p).trans
      (mul_nonneg z.le (sub_nonneg.mpr k))))⟩
  · refine ⟨?_,q⟩
    apply nonpos_of_mul_nonpos_right _ t
    exact (sub_nonpos.mp (e.symm.trans_le q)).trans
      (mul_nonpos_of_nonneg_of_nonpos z.le (sub_nonpos.mpr k))

theorem seam_bound (ha : dot a.1 a.1 = 1) (hb : dot b.1 b.1 = 1) (ne : a.1 ≠ -b.1)
    (hc : dot c.1 c.1 = 1) :
    let d := child a b c
    |det a b c|/2 ≤ |det a c d| ∧ |det a b c|/2 ≤ |det b c d| := by
  have pos := ratio_pos ha hb ne hc
  obtain ⟨_,e,f⟩ := child_determinants ha hb ne hc
  simp only [e,f,and_self,abs_mul,abs_neg,abs_of_pos (by positivity : 0 < (1+ratio a b c)/2)]
  linarith only [mul_nonneg pos.le (abs_nonneg (det a b c))]

theorem joint_slack (ha : dot a.1 a.1 = 1) (hb : dot b.1 b.1 = 1) (ne : a.1 ≠ -b.1)
    (hc : dot c.1 c.1 = 1) (ca : c.1 ≠ a.1) (pc : 0 < radius a c)
    (pd : 0 < radius b (child a b c)) (τ : ℝ) {P Q : R} (eq : P.2.2 = Q.2.2)
    (meet : world a (SaddleShell.placed τ P) = world b (SaddleShell.placed τ Q)) :
    let L := side τ ha hc ca pc
    let M := side τ hb (child_unit ha hb ne hc) (inversion ha hb ne hc ca).1 pd
    (0 ≤ L.slack P.1 P.2.1 P.2.2 ↔ 0 ≤ M.slack Q.1 Q.2.1 Q.2.2) ∧
    (L.slack P.1 P.2.1 P.2.2 = 0 ↔ M.slack Q.1 Q.2.1 Q.2.2 = 0) := by
  have u : residual a (world a (SaddleShell.placed τ P)) =
      residual b (world a (SaddleShell.placed τ P)) := by
    rw [world_front ha,meet,world_front hb]
    simp only [SaddleShell.placed,eq]
  obtain ⟨h,k,_⟩ := miter ha hb ne hc u
  simp only [side_inside,side_boundary,←meet]
  exact ⟨h.symm,k.symm⟩

#print axioms joint_slack
#print axioms seam_bound
#print axioms child_nonflat
#print axioms miter
#print axioms combined
end SaddleMount.Strip
end
