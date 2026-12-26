import LineUnique

namespace FreeNet
noncomputable section
open SaddleShell Set Real
variable {E V : Type} [Fintype E] [Fintype V]
variable {G : Network E V} {j₀ : V} {a : E → Bool}
variable {H : Ports (Pin E V)} {μ : ℝ} {F : Family H μ} {C : Cuts F}
variable {B : Fitted G j₀ a C} {D : Attach C} {i : Pin E V}

def RootFixed (C : Cuts F) (move : Run C) :=
  ∀ p : C.Mark none, p.on .front → ∀ t ∈ Icc (0:ℝ) 4, move p t = p.home

theorem root_stays (S : Schedule B.axes C) (D : Attach C) :
    RootFixed C (S.bloom (B.dock D)) := by
  intro p hp t _
  have h := p.stationary (Or.inl hp.1)
  change S.bloom (B.dock D) p t = p.home
  unfold Schedule.bloom
  split
  · unfold Schedule.run
    split
    · rw [p.fixed_at_zero hp.2,p.at_one]
    · exact h
  · rw [Docking.releaseAt,Dock.fixed ((B.dock D).coord_front p (p.on_front hp))]
    simp only [Docking.coord,Homeomorph.symm_apply_apply,Axes.carry]
    exact h

structure FrontMotion {ι : Type*} {H : Ports ι} {μ : ℝ} {F : Family H μ}
    {C : Cuts F} {A : Axes F} (W : Docking A C) where
  move : ∀ {m}, C.Mark m → ℝ → Point
  continuous : ∀ {m} (a : C.Mark m), Continuous (move a)
  start : ∀ {m} (a : C.Mark m), move a 0 = a.home
  finish : ∀ {m} (a : C.Mark m), move a 4 = W.net a
  rigid : ∀ {m} {p q : C.Mark m}, p.on .front → q.on .front →
    ∀ t ∈ Icc (0:ℝ) 4, sqDist (move p t) (move q t) = sqDist p.home q.home
  retains : ∀ {m n} (p : C.Mark m) (q : C.Mark n), p.on .front → q.on .front →
    p.home = q.home → ∀ t ∈ Icc (0:ℝ) 4, move p t = move q t

def restrictFront {ι : Type*} {H : Ports ι} {μ : ℝ} {F : Family H μ}
    {C : Cuts F} {A : Axes F} {W : Docking A C} (M : Motion W) : FrontMotion W where
  move := M.move
  continuous := M.continuous
  start := M.start
  finish := M.finish
  rigid hp hq := M.rigid hp hq
  retains p q hp hq := M.retains p q (.inl hp.1) (.inl hq.1)

namespace Fitted
variable (B)

include B

theorem axis_at (p : C.Mark (some i)) (h : F.proj i p.home = (0,0)) :
    ∃ z, (axisFrame i).basis p.home = (0,0,z) := by
  have eq := Prod.mk.inj ((B.sectionEq i p.home).trans h)
  exact ⟨_,Prod.ext eq.1 (Prod.ext eq.2 rfl)⟩

theorem tip_at (i : Pin E V) :
    ∃ p : C.Mark (some i), p.on .front ∧
      ∃ r z, 0 < r ∧ (axisFrame i).basis p.home = radial (F.φ i) r z := by
  obtain ⟨p,hp,r,hr,he⟩ := C.tip i
  have eq := Prod.mk.inj ((B.sectionEq i p.home).trans he)
  simp only [zero_add] at eq
  exact ⟨p,hp,r,_,hr,Prod.ext eq.1 (Prod.ext eq.2 rfl)⟩

variable (M : FrontMotion (B.dock D))

theorem invariants (fix : RootFixed C M.move) (p : C.Mark (some i)) (hp : p.on .front)
    {r z t : ℝ} (he : (axisFrame i).basis p.home = radial (F.φ i) r z)
    (ht : t ∈ Icc (0:ℝ) 4) :
    let P := (axisFrame i).basis (M.move p t)
    P.2.2 = z ∧ P.1^2+P.2.1^2 = r^2 := by
  intro P
  have aux (x : ℝ) (hx : x ∈ Icc (H.a i) (H.b i)) :
      ∃ w, (axisFrame i).basis ((F.panel (some i)).chart (x,1,0)) = (0,0,w) ∧
        sqDist P (0,0,w) = sqDist (radial (F.φ i) r z) (0,0,w) := by
    obtain ⟨u,v,hu,hv,hx',huv,h⟩ := C.anchor_at i x hx
    obtain ⟨w,hw⟩ := B.axis_at u h
    have mv : M.move u t = u.home :=
      (M.retains u v hu hv huv t ht).trans ((fix v hv t ht).trans huv.symm)
    refine ⟨w,by rw [← hx',hw],?_⟩
    rw [← hw,← he]
    have d := M.rigid hp hu t ht
    rw [mv] at d
    unfold P
    rwa [(axisFrame i).rigid,(axisFrame i).rigid]
  have hab := H.length i
  obtain ⟨l,hl,dl⟩ := aux (H.a i) ⟨le_rfl,hab.le⟩
  obtain ⟨u,hu,du⟩ := aux (H.b i) ⟨hab.le,le_rfl⟩
  have ne : l ≠ u := by
    intro bad
    subst u
    have h (x : ℝ) (hx : x ∈ Icc (H.a i) (H.b i)) :
        (x,1,0) ∈ H.block (some i) :=
      ⟨hx,⟨le_rfl,le_add_of_nonneg_right (H.tent_nonneg i x)⟩,le_rfl,zero_le_one⟩
    have eq := (axisFrame i).basis.injective (hl.trans hu.symm)
    exact hab.ne (congrArg Prod.fst ((F.panel (some i)).chart_inj
      (h _ ⟨le_rfl,hab.le⟩) (h _ ⟨hab.le,le_rfl⟩) eq))
  have h := fixed_line ne dl du
  exact ⟨h.1,h.2.trans (radial_norm _ _ _)⟩

end Fitted
end
end FreeNet
