import ShellDock

namespace SaddleShell
noncomputable section
open Set Real

variable {ι : Type*} {H : Ports ι} {μ : ℝ} {F : Family H μ}
    {C : Cuts F} {A : Axes F} {i : ι} {m n : Option ι} {P Q : Point}

abbrev Cuts.line (C : Cuts F) := (F.panel none).K C.bridge
abbrev Family.rootT (F : Family H μ) := (F.panel none).t

def bridgeCoordinates (I : Side) (P : Point) : Point :=
  (excess I.a I.b I.h P.1 P.2.1,P.2.2,I.a*P.2.1-I.b*P.1)

structure Docking (A : Axes F) (C : Cuts F) where
  frame : Point ≃ₜ Point
  isometry : ∀ P Q, sqDist (frame P) (frame Q) = sqDist P Q
  root : ∀ P, frame ((F.panel none).E.f P) = bridgeCoordinates C.line P
  shared : ∀ i P, (frame P).2.1 = (F.proj i P).2
  remote : ∀ i, ∀ P ∈ (F.panel (some i)).front,
    (frame (A.rotate i 0 0 π P)).1 ≤ -F.η
  offset : C.line.shift ∈ Icc (μ^10) ((1+μ^4)*μ^10)
  others : ∀ j, j ≠ C.bridge → 0 < ((F.panel none).K j).shift →
    ((F.panel none).K j).shift ∈ Icc ((1-μ^4)*μ^10) (μ^10)

namespace Docking
variable (B : Docking A C)

def coord (a : C.Mark m) := B.frame (A.carry (fun _ => π) a)

theorem root_coord (a : C.Mark none) :
    B.coord a = bridgeCoordinates C.line (a.localAt 0) := B.root _

theorem root_height (a : C.Mark none) : (B.coord a).2.1 = a.height :=
  congrArg (fun Z : Point => Z.2.1) (B.root_coord a)

theorem blade_height (a : C.Mark (some i)) :
    (a.Rear → (B.coord a).2.1 = F.rootT) ∧ (¬ a.Rear → (B.coord a).2.1 = 0) := by
  change (a.Rear → (B.frame (A.swing a π)).2.1 = F.rootT) ∧
    (¬ a.Rear → (B.frame (A.swing a π)).2.1 = 0)
  rw [B.shared i]
  constructor
  · intro hr
    obtain ⟨_,_,he,_⟩ := A.back_ray a hr π
    rw [he,ray_flat]
  · intro hf
    obtain ⟨_,_,he,_⟩ := A.front_ray a hf π
    rw [he,ray_flat]

theorem blade_away (a : C.Mark (some i)) : (B.coord a).1 < 0 := by
  obtain ⟨P,hp,hs⟩ := A.swing_tube a π
  have hh := B.remote i P hp
  rw [← B.isometry] at hs
  have hr := radius_pos (F.panel none).F.small.1
  have hη : 20*radius μ < F.η := by
    have ht := (scale_tube (F.panel none).F.small F.far).1
    rw [mul_div_assoc] at ht
    unfold radius at *
    linarith
  let X := B.frame (A.swing a π)
  let Y := B.frame (A.rotate i 0 0 π P)
  change sqDist X Y ≤ _ at hs
  change Y.1 ≤ _ at hh
  change X.1 < 0
  unfold sqDist at hs
  have hx : X.1-Y.1 ≤ 20*radius μ := by
    nlinarith [sq_nonneg (X.2.1-Y.2.1),sq_nonneg (X.2.2-Y.2.2)]
  linarith

theorem strip_coord (a : C.Mark none) (he : a.mode = none)
    (hs : OnSide (F.panel none).K C.bridge a.pos.1 a.pos.2.1 a.pos.2.2) :
    (B.coord a).1 = a.pos.2.2*C.line.shift ∧ (B.coord a).2.1 = a.pos.2.2*F.rootT := by
  rw [B.root_coord]
  simp only [bridgeCoordinates,Cuts.Mark.localAt,he,Panel.trace,placed]
  have hh : C.line.slack a.pos.1 a.pos.2.1 a.pos.2.2 = 0 := hs.2
  unfold Side.slack at hh
  exact ⟨by unfold excess; linarith,trivial⟩

theorem interior_coord (a : C.Mark none) (hn : a.height ≠ 0) (hr : ¬ a.Rear) :
    Dock.sloping C.line.shift F.rootT (B.coord a) := by
  obtain ⟨hs,he⟩ := a.on_bridge hn hr
  obtain ⟨hx,hv⟩ := B.strip_coord a he hs
  have hp : a.pos.2.2 ∈ UnitRange := hs.1.1
  rw [B.root_height] at hv
  refine ⟨a.pos.2.2,⟨lt_of_le_of_ne hp.1 ?_,lt_of_le_of_ne hp.2 ?_⟩,hx,B.root_height a |>.trans hv⟩
  · intro h
    exact hn (by rw [hv,← h,zero_mul])
  · intro h
    exact hr (by unfold Cuts.Mark.Rear; rw [hv,h,one_mul])

theorem bound_front (a : C.Mark none) (hf : a.height = 0) :
    (B.coord a).1 < spanLen C.line.shift F.rootT := by
  have hm := a.material
  rw [B.root_coord]
  unfold Cuts.Mark.height Cuts.Mark.localAt at hf
  unfold Cuts.Mark.localAt
  cases he : a.mode <;> rw [he] at hm hf
  · have hp : a.pos.2.2 = 0 :=
      (mul_eq_zero.mp (show a.pos.2.2*F.rootT = 0 from hf)).resolve_right
        (F.panel none).positive.ne'
    have h : 0 ≤ C.line.slack a.pos.1 a.pos.2.1 a.pos.2.2 := a.exterior.1.2 C.bridge
    rw [hp] at h
    unfold Side.slack at h
    have hl : 0 < spanLen C.line.shift F.rootT := by
      have h1 : 0 < F.rootT := (F.panel none).positive
      unfold spanLen
      positivity
    simp only [bridgeCoordinates,Panel.trace,placed,excess]
    linarith
  · rename_i j
    have hne : j ≠ C.bridge := by
      intro h
      exact hm.2.2 (congrArg some h.symm)
    let M := F.panel none
    have ht : F.rootT < μ/2 := by
      have hh := (scale_tube M.F.small F.far).2
      rw [mul_div_assoc] at hh
      have hb := thickness M.F.small M.size.1.2
      have hpos := radius_pos M.F.small.1
      unfold radius at *
      change M.t < _
      linarith
    exact M.F.final_support hne hm.1 M.positive ht (B.others j hne hm.2.1) B.offset

theorem admissible (a : C.Mark m) :
    Dock.admissible C.line.shift F.rootT (B.coord a) := by
  cases m with
  | none =>
    by_cases h : a.height = 0
    · exact .inl ⟨(B.root_height a).trans h,B.bound_front a h⟩
    by_cases hr : a.Rear
    · refine .inr (.inl ⟨(B.root_height a).trans hr,?_⟩)
      rw [B.root_coord]
      have hh : -C.line.shift ≤ (sectionAt C.line (a.localAt 0)).1 :=
        a.local_rear hr C.bridge
      simp only [sectionAt,Side.slack] at hh
      simp only [bridgeCoordinates,excess]
      linarith
    exact .inr (.inr (B.interior_coord a h hr))
  | some i =>
    have hh := B.blade_away a
    have hs : 0 < C.line.shift := C.outward none _ C.legal
    by_cases hr : a.Rear
    · exact .inr (.inl ⟨(B.blade_height a).1 hr,hh.le.trans hs.le⟩)
    exact .inl ⟨(B.blade_height a).2 hr,hh.trans (by unfold spanLen; positivity)⟩

end Docking
end
end SaddleShell
