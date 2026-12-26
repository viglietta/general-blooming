import ShellOpening

namespace SaddleShell
noncomputable section
open Set Real

variable {ι : Type*} {H : Ports ι} {μ : ℝ} {F : Family H μ}
  {C : Cuts F} {i j : ι} {P Q : Point} {m : Option ι}

def Family.dx (F : Family H μ) (i : ι) :=
  inset (F.φ i) (F.panel none).t (F.panel (some i)).t

def Family.dy (F : Family H μ) (i : ι) :=
  inset (F.φ i) (F.panel (some i)).t (F.panel none).t

theorem Family.dx_bounds (F : Family H μ) (i : ι) :
    4/5*(μ^10)^2 < F.dx i ∧ F.dx i < 13/10*(μ^10)^2 :=
  (F.panel none).F.sized_inset (F.panel (some i)).F
    (F.panel none).size (F.panel (some i)).size (F.angle i)

theorem Family.dy_bounds (F : Family H μ) (i : ι) :
    4/5*(μ^10)^2 < F.dy i ∧ F.dy i < 13/10*(μ^10)^2 :=
  (F.panel (some i)).F.sized_inset (F.panel none).F
    (F.panel (some i)).size (F.panel none).size (F.angle i)

theorem Family.layer_bound (F : Family H μ) (i : ι) :
    3*(F.panel none).t/4 ≤ F.dx i := by
  let M := F.panel none
  have ht := M.size.1.2
  have h4 := quarter_power M.F.small
  have h := mul_le_mul_of_nonneg_right
    (show 1+μ^4 ≤ 101/100 by linarith) (sq_nonneg (μ^10))
  change 3*M.t/4 ≤ F.dx i
  linarith [(F.dx_bounds i).1,sq_nonneg (μ^10)]

structure Axes (F : Family H μ) where
  basis : ι → Point ≃ₜ Point
  sectionEq : ∀ i P, ((basis i P).1,(basis i P).2.1) = F.proj i P
  isometry : ∀ i P Q, sqDist (basis i P) (basis i Q) = sqDist P Q

namespace Axes
variable (A : Axes F) {D t r φ : ℝ}

def rotate (i : ι) (D t φ : ℝ) (P : Point) :=
  (A.basis i).symm (turn D t (φ-F.φ i) (A.basis i P))

theorem rotate_cont (i : ι) (D t : ℝ) (P : Point) :
    Continuous (fun φ => A.rotate i D t φ P) :=
  (A.basis i).symm.continuous.comp
    ((continuous_turn D t (A.basis i P)).comp (continuous_id.sub continuous_const))

@[simp] theorem rotate_start (i : ι) (D t : ℝ) (P : Point) :
    A.rotate i D t (F.φ i) P = P := by simp [rotate]

theorem rotate_rigid (i : ι) (D t φ : ℝ) (P Q : Point) :
    sqDist (A.rotate i D t φ P) (A.rotate i D t φ Q) = sqDist P Q := by
  rw [← A.isometry i]
  simp only [rotate,Homeomorph.apply_symm_apply,turn_rigid,A.isometry]

theorem rotate_inj (i : ι) (D t φ : ℝ) : Function.Injective (A.rotate i D t φ) := by
  intro P Q he
  have h := A.rotate_rigid i D t φ P Q
  rw [he] at h
  unfold sqDist at h
  simp only [sub_self,zero_pow (by decide : 2 ≠ 0),zero_add] at h
  have h1 := sq_nonneg (P.1-Q.1)
  have h2 := sq_nonneg (P.2.1-Q.2.1)
  have h3 := sq_nonneg (P.2.2-Q.2.2)
  exact Prod.ext (by nlinarith) (Prod.ext (by nlinarith) (by nlinarith))

theorem rotate_ray (h : F.proj i P = ray D t (F.φ i) r) (φ : ℝ) :
    F.proj i (A.rotate i D t φ P) = ray D t φ r := by
  have hs := (A.sectionEq i P).trans h
  have ht := turn_ray D t (φ-F.φ i) (F.φ i) r (A.basis i P).2.2
  rw [show F.φ i + (φ-F.φ i) = φ by ring,← hs] at ht
  rw [← A.sectionEq]
  simp only [rotate,Homeomorph.apply_symm_apply]
  change turn D t (φ-F.φ i) (A.basis i P) =
    ((ray D t φ r).1,(ray D t φ r).2,(A.basis i P).2.2) at ht
  rw [ht]

theorem rotate_center (h : F.proj i P = (D,t)) (φ : ℝ) :
    A.rotate i D t φ P = P := by
  have hs := Prod.mk.inj ((A.sectionEq i P).trans h)
  apply (A.basis i).injective
  simp only [rotate,Homeomorph.apply_symm_apply]
  apply Prod.ext
  · simp [turn,hs.1,hs.2]
  · apply Prod.ext
    · simp [turn,hs.1,hs.2]
    · rfl

theorem rotate_bound (i : ι) (φ : ℝ) (h : sqDist P Q ≤ (10*radius μ)^2) :
    sqDist (A.rotate i (F.dx i) (F.panel none).t φ P) (A.rotate i 0 0 φ Q) ≤
      (20*radius μ)^2 := by
  have hh := axis_scale (F.panel none).F.small
    (show F.dx i ∈ Icc 0 (13/10*(μ^10)^2) from
      ⟨by linarith [(F.dx_bounds i).1,sq_nonneg (μ^10)],(F.dx_bounds i).2.le⟩)
    ⟨(F.panel none).positive.le,(F.panel none).size.1.2⟩
  rw [← A.isometry i]
  simp only [rotate,Homeomorph.apply_symm_apply]
  exact rotating_tube ((A.isometry i P Q).le.trans h) hh _

end Axes

namespace Cuts.Mark

def height (a : C.Mark m) := (a.localAt 0).2.2

def Rear (a : C.Mark m) := a.height = (F.panel m).t

theorem zero_or_rear (a : C.Mark (some i)) : a.height = 0 ∨ a.Rear := by
  have hm := a.material
  unfold Rear height localAt
  cases h : a.mode with
  | none =>
    rw [h] at hm
    rcases hm with ⟨_,h0|h1⟩ | ⟨j,hj,_⟩
    · exact Or.inl (by simp [Panel.trace,placed,h0])
    · exact Or.inr (by simp [Panel.trace,placed,h1])
    · contradiction
  | some j => exact Or.inl (by simp [Panel.trace,pose])

theorem rear_state (a : C.Mark m) (hr : a.Rear) :
    a.localAt 0 = placed (F.panel m).t a.pos ∧ a.pos.2.2 = 1 := by
  unfold Rear height localAt at hr
  unfold localAt
  cases h : a.mode with
  | none =>
    rw [h] at hr
    exact ⟨rfl,mul_right_cancel₀ (F.panel m).positive.ne'
      ((show a.pos.2.2*(F.panel m).t = (F.panel m).t from hr).trans (one_mul _).symm)⟩
  | some j =>
    rw [h] at hr
    simp [Panel.trace,pose,(F.panel m).positive.ne] at hr

theorem local_front (a : C.Mark m) (h : a.height = 0)
    (j : Fin ((F.panel m).n+1)) (hs : 4/5*(μ^10)^2 < -((F.panel m).K j).shift) :
    0 ≤ (sectionAt ((F.panel m).K j) (a.localAt 0)).1 :=
  ((F.panel m).F.inward (F.panel m).size hs a.material h).1

theorem local_rear (a : C.Mark m) (h : a.Rear) (j : Fin ((F.panel m).n+1)) :
    -((F.panel m).K j).shift ≤ (sectionAt ((F.panel m).K j) (a.localAt 0)).1 := by
  obtain ⟨he,hp⟩ := a.rear_state h
  have hi := a.exterior.1.2 j
  rw [hp] at hi
  rw [he]
  simp only [sectionAt,placed]
  unfold Side.slack at hi ⊢
  linarith

end Cuts.Mark
end
end SaddleShell
