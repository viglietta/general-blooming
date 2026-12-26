import TerminalPlane

namespace SaddleMount.Strip.Terminal
open ExplicitNormal EffectivePlane

variable {a b c : Plane} {l : ℚ}

theorem minors (a b c : Plane) (u v : ℚ) :
    let d := u • (c - v • (a-b))
    det a b d = u * det a b c ∧ det a c d = -(u*v) * det a b c ∧
    det b c d = -(u*v) * det a b c := by
  simp only [det,Prod.smul_fst,Prod.fst_sub,cross,dot]
  refine ⟨?_,?_,?_⟩ <;> simp <;> ring

theorem seam (h : dot c.1 c.1 = 1) (d : det a b c ≠ 0) (hl : 0 < l) (k : ℕ) :
    let e := out a b c l k
    dot e.1 e.1 = 1 ∧ det a b e ≠ 0 ∧ det a c e ≠ 0 ∧ det b c e ≠ 0 ∧
    meet a b e = meet a b c ∧ ∀ s : ℚ, rear a b e s = rear a b c s := by
  intro e
  obtain ⟨p,q,_,_,unit⟩ := controls h d hl k
  obtain ⟨h₁,h₂,h₃⟩ := minors a b c (factor a b c l k) (tilt a b c l k)
  have ne : det a b e ≠ 0 := h₁.trans_ne (mul_ne_zero p.ne' d)
  have z := mul_ne_zero (neg_ne_zero.mpr (mul_pos p q).ne') d
  have f (s : ℚ) : rear a b e s = rear a b c s := by
    obtain ⟨u,v,w⟩ := incidence (a:=offset a s) (b:=offset b s) (c:=c) d
    refine meet_eq (a:=offset a s) (b:=offset b s) (c:=e) ne u v ?_
    simp only [e,out,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,smul_eq_mul]
    rw [dot_comm,dot_scale,dot_sub,dot_scale,dot_sub,dot_comm c.1,dot_comm a.1,dot_comm b.1]
    simp only [rear,offset] at u v w ⊢
    rw [u,v,w]
    ring
  have r := f 0
  simp only [rear,offset,add_zero,Prod.mk.eta] at r
  exact ⟨unit,ne,h₂.trans_ne z,h₃.trans_ne z,r,f⟩

theorem slack (a b c : Plane) (u v : ℚ) (x : R) :
    residual (u • (c-v • (a-b))) x =
      u * (residual c x - v * (residual a x - residual b x)) := by
  simp [EffectivePlane.residual,lift,inner]
  ring

theorem localInterior (h : dot c.1 c.1 = 1) (d : det a b c ≠ 0)
    (hl : 0 < l) (k : ℕ) (x : R) :
    let e := out a b c l k
    (residual c x ≤ 0 ∧ residual e x ≤ 0) ↔
      (residual b x ≤ residual a x ∧ residual c x ≤ 0) ∨
      (residual a x ≤ residual b x ∧ residual e x ≤ 0) := by
  obtain ⟨p,q,_⟩ := controls h d hl k
  have u : (0:ℝ) < factor a b c l k := by exact_mod_cast p
  have v : (0:ℝ) < tilt a b c l k := by exact_mod_cast q
  have hm (z : ℝ) : (factor a b c l k:ℝ) * z ≤ 0 ↔ z ≤ 0 :=
    ⟨fun e => nonpos_of_mul_nonpos_right e u,fun e => mul_nonpos_of_nonneg_of_nonpos u.le e⟩
  simp only [out,slack,hm]
  constructor
  · rintro ⟨x₁,x₂⟩
    exact (le_total (residual b x) (residual a x)).imp (fun z => ⟨z,x₁⟩) (fun z => ⟨z,x₂⟩)
  rintro (⟨g,r⟩|⟨g,r⟩)
  · exact ⟨r,sub_nonpos.mpr (r.trans (mul_nonneg v.le (sub_nonneg.mpr g)))⟩
  · exact ⟨(sub_nonpos.mp r).trans (mul_nonpos_of_nonneg_of_nonpos v.le (sub_nonpos.mpr g)),r⟩

#print axioms seam
#print axioms localInterior
end SaddleMount.Strip.Terminal
