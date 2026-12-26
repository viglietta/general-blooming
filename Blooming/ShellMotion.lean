import ShellPanel

namespace SaddleShell
noncomputable section

abbrev Point := ℝ × ℝ × ℝ

def sqDist (P Q : Point) : ℝ :=
  (P.1-Q.1)^2+(P.2.1-Q.2.1)^2+(P.2.2-Q.2.2)^2

def placed (t : ℝ) (P : Point) : Point := (P.1,P.2.1,P.2.2*t)

def pose (I : Side) (t τ : ℝ) (P : Point) : Point :=
  let Z := push I.a I.b (gain I.shift t τ) P.2.2 P.1 P.2.1
  (Z.1,Z.2,P.2.2*τ*t)

def sectionAt (H : Side) (P : Point) : ℝ × ℝ :=
  (H.slack P.1 P.2.1 0,P.2.2)

variable {ι : Type*} {L : ι → Side} {p q x y z w t τ D : ℝ}
    {I H : Side} {i h : ι} {P Q R : Point}

theorem pose_continuous (I : Side) (t : ℝ) (P : Point) :
    Continuous (fun τ => pose I t τ P) := by
  unfold pose push gain
  fun_prop

theorem pose_start (hI : 0 < I.shift) (P : Point) (t : ℝ) :
    pose I t 1 P = placed t P := by
  simp [pose,placed,push,gain_closed hI]

theorem pose_fixed (I : Side) (x y t τ : ℝ) :
    pose I t τ (x,y,0) = (x,y,0) := by
  simp [pose,push]

theorem pose_rigid (hP : I.slack P.1 P.2.1 P.2.2 = 0)
    (hQ : I.slack Q.1 Q.2.1 Q.2.2 = 0)
    (t : ℝ) (hτ : τ ∈ Set.Icc (0:ℝ) 1) :
    sqDist (pose I t τ P) (pose I t τ Q) = sqDist (placed t P) (placed t Q) := by
  unfold Side.slack at hP hQ
  simp only [sqDist,pose,push,placed]
  linear_combination
    ((P.2.2-Q.2.2)*gain I.shift t τ)^2 * I.unit
    - 2*(P.2.2-Q.2.2)*gain I.shift t τ * (hP-hQ)
    + (P.2.2-Q.2.2)^2 * gain_length I.shift t hτ

theorem pose_bases (hi : OnSide L i x y p) (hI : 0 < (L i).shift)
    (ht : 0 < t) (hτ : τ ∈ Set.Ico (0:ℝ) 1) :
    (pose (L i) t τ (x,y,p)).2.2 < t ∧
    ((z,w,(0:ℝ)) ∈ cell L → pose (L i) t τ (x,y,p) = (z,w,0) →
      p = 0 ∧ x = z ∧ y = w) := by
  have hp : p ∈ Set.Icc (0:ℝ) 1 := hi.1.1
  rcases hp.1.eq_or_lt with he | hp'
  · subst p
    rw [pose_fixed]
    exact ⟨ht,fun _ h => ⟨rfl,(Prod.mk.inj h).1,(Prod.mk.inj (Prod.mk.inj h).2).1⟩⟩
  obtain ⟨hf,hr⟩ := strip_front_rear hI ht hτ (show p ∈ Set.Ioc (0:ℝ) 1 from ⟨hp',hp.2⟩)
  refine ⟨hr,?_⟩
  intro hq h
  have hxy : push (L i).a (L i).b (gain (L i).shift t τ) p x y = (z,w) :=
    congrArg (fun Z : Point => (Z.1,Z.2.1)) h
  have hu : (L i).a*(L i).a+(L i).b*(L i).b = 1 := by linarith [(L i).unit]
  have he := excess_push (L i).a (L i).b (L i).h (L i).a (L i).b
    (gain (L i).shift t τ) p x y
  rw [hxy,hu] at he
  have hi' := hi.2
  have hq' : 0 ≤ (L i).slack z w 0 := hq.2 i
  unfold excess at he
  unfold Side.slack at hi' hq'
  exfalso
  linarith

def Wedge (H : Side) (t : ℝ) (P Z : Point) : Prop :=
  (sectionAt H Z).2 * (-H.shift) ≤ (sectionAt H Z).1 * t ∧
  ((sectionAt H Z).2 * (-H.shift) = (sectionAt H Z).1 * t →
    Z = placed t P ∧ H.slack P.1 P.2.1 P.2.2 = 0)

theorem fixed_wedge (hP : P ∈ cell L) (ht : 0 < t) (h : ι) :
    Wedge (L h) t P (placed t P) := by
  have hs := hP.2 h
  simp only [Wedge,sectionAt,placed,Side.slack]
  unfold Side.slack at hs
  refine ⟨by linarith [mul_nonneg hs ht.le],fun he => ⟨trivial,?_⟩⟩
  apply mul_right_cancel₀ ht.ne'
  linarith

theorem moving_wedge (hi : OnSide L i x y p)
    (hI : 0 < (L i).shift) (ht : 0 < t) (hτ : τ ∈ Set.Ico (0:ℝ) 1)
    (hsize : t^2 < (L i).shift * (-(L h).shift)) :
    Wedge (L h) t (x,y,p) (pose (L i) t τ (x,y,p)) := by
  have hs : 0 ≤ (L h).slack x y p := hi.1.2 h
  have hr : p * (-(L h).shift) ≤ (L h).slack x y 0 := by
    unfold Side.slack at hs ⊢
    linarith
  let c := -((L h).a*(L i).a+(L h).b*(L i).b)
  have hc : -1 ≤ c := by
    unfold c
    nlinarith [(L h).unit,(L i).unit,sq_nonneg ((L h).a-(L i).a),
      sq_nonneg ((L h).b-(L i).b)]
  have he : (sectionAt (L h) (pose (L i) t τ (x,y,p))).1 =
      (L h).slack x y 0 + p*gain (L i).shift t τ*c := by
    simp only [sectionAt,pose,push,Side.slack,c]
    ring
  obtain ⟨hle,himp⟩ := strip_miter hI ht hsize hτ hi.1.1.1 hr hc
  unfold Wedge
  rw [he]
  refine ⟨hle,fun hh => ?_⟩
  obtain ⟨rfl,h0⟩ := himp hh
  exact ⟨by simp [pose_fixed,placed],h0⟩

theorem wedge_contact {K : Side} {T φ : ℝ} {U Z : Point}
    (hm : inLeaf φ (-K.shift) T = (-H.shift,t)) (ht : 0 < t) (hT : 0 < T)
    (hf : Wedge H t P U) (hg : Wedge K T Q Z)
    (he : sectionAt H U = inLeaf φ (sectionAt K Z).1 (sectionAt K Z).2) :
    U = placed t P ∧ Z = placed T Q ∧ H.slack P.1 P.2.1 P.2.2 = 0 ∧
      K.slack Q.1 Q.2.1 Q.2.2 = 0 ∧ P.2.2 = Q.2.2 := by
  obtain ⟨a,b⟩ := miter_contact hm hf.1 hg.1 he
  obtain ⟨rfl,h1⟩ := hf.2 a.symm
  obtain ⟨rfl,h2⟩ := hg.2 b.symm
  have hr : (sectionAt H (placed t P)).1 = P.2.2 * (-H.shift) := by
    simp only [sectionAt,placed,Side.slack]
    unfold Side.slack at h1
    linarith
  have hs : (sectionAt K (placed T Q)).1 = Q.2.2 * (-K.shift) := by
    simp only [sectionAt,placed,Side.slack]
    unfold Side.slack at h2
    linarith
  exact ⟨rfl,rfl,h1,h2,(cell_contact hm ht hT hr.ge hs.ge he).2.2⟩

end
end SaddleShell
