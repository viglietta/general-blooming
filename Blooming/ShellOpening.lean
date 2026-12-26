import ShellFaces

namespace SaddleShell
noncomputable section
open Set

variable {ι : Type*} {H : Ports ι} {μ τ : ℝ}
  {F : Family H μ} {m n : Option ι} {P Q : Point}

structure Cuts (F : Family H μ) where
  bridge : Fin ((F.panel none).n+1)
  legal : ¬ F.joinedSide none bridge
  outward : ∀ m j, ¬ F.joinedSide m j → 0 < ((F.panel m).K j).shift
  maximum : ∀ j, ((F.panel none).K j).shift ≤ ((F.panel none).K bridge).shift

namespace Cuts
variable (C : Cuts F)

def fixed : ∀ m, Option (Fin ((F.panel m).n+1))
  | none => some C.bridge
  | some _ => none

theorem fixed_bridge (m : Option ι) : Panel.Bridge (F.panel m).K (C.fixed m) := by
  intro j hj
  cases m with
  | none =>
    have hh : C.bridge = j := Option.some.inj hj
    subst j
    exact ⟨C.outward none _ C.legal,C.maximum⟩
  | some i => contradiction

structure Mark (m : Option ι) where
  pos : Point
  mode : Option (Fin ((F.panel m).n+1))
  exterior : pos ∈ F.outside m
  material : Panel.Material (F.panel m).K (C.fixed m) pos mode

theorem has_mark (hp : P ∈ F.outside m) : ∃ a : C.Mark m, a.pos = P := by
  rcases hp.2 with h0|h1|⟨j,hj,he⟩
  · exact ⟨⟨P,none,hp,.inl ⟨hp.1,.inl h0⟩⟩,rfl⟩
  · exact ⟨⟨P,none,hp,.inl ⟨hp.1,.inr h1⟩⟩,rfl⟩
  have hs : OnSide (F.panel m).K j P.1 P.2.1 P.2.2 := ⟨hp.1,he⟩
  by_cases h : C.fixed m = some j
  · exact ⟨⟨P,none,hp,.inr ⟨j,h,hs⟩⟩,rfl⟩
  · exact ⟨⟨P,some j,hp,⟨hs,C.outward _ _ hj,h⟩⟩,rfl⟩

variable {C}

def Mark.localAt (a : C.Mark m) (τ : ℝ) :=
  Panel.trace (F.panel m).K (F.panel m).t a.pos a.mode τ

def Mark.world (a : C.Mark m) (τ : ℝ) := (F.panel m).E.f (a.localAt τ)

theorem Mark.cont (a : C.Mark m) : Continuous a.world :=
  (F.panel m).E.cont.comp (Panel.trace_continuous _ _ _ _)

theorem Mark.at_one (a : C.Mark m) : a.world 1 = (F.panel m).physical a.pos := by
  unfold world localAt Model.physical
  rw [Panel.trace_start a.material]

theorem Mark.fixed_at_zero (a : C.Mark m) (h : a.pos.2.2 = 0) :
    ∀ τ, a.world τ = a.world 1 := by
  intro τ
  rw [a.at_one]
  unfold world localAt Model.physical
  cases he : a.mode <;> simp [Panel.trace,pose,placed,push,h]

theorem Mark.rigid (a b : C.Mark m) (he : a.mode = b.mode) (ht : τ ∈ UnitRange) :
    sqDist (a.world τ) (b.world τ) = sqDist (a.world 1) (b.world 1) := by
  rw [a.at_one,b.at_one]
  unfold Model.physical world localAt
  rw [(F.panel m).E.rigid,(F.panel m).E.rigid,he]
  exact Panel.trace_rigid (he ▸ a.material) b.material ht _

theorem Mark.tube (a : C.Mark m) (ht : τ ∈ UnitRange) :
    ∃ Q ∈ (F.panel m).front, sqDist (a.world τ) Q ≤ (10*radius μ)^2 := by
  let M := F.panel m
  have ht' := (thickness M.F.small M.size.1.2).le
  have hh : ∃ z w, (z,w,(0:ℝ)) ∈ cell M.K ∧
      sqDist (a.localAt τ) (z,w,0) ≤ (10*radius μ)^2 := by
    unfold Mark.localAt
    have hmat := a.material
    cases h : a.mode with
    | none =>
      exact M.F.cell_tube (x := a.pos.1) (y := a.pos.2.1) (p := a.pos.2.2)
        a.exterior.1 M.positive ht'
    | some j =>
      rw [h] at hmat
      obtain ⟨z,w,hz,hb⟩ := M.F.strip_tube (x := a.pos.1) (y := a.pos.2.1)
        (p := a.pos.2.2) (i := j) hmat.1 hmat.2.1 M.positive ht' ht
      exact ⟨z,w,hz.1,hb⟩
  obtain ⟨z,w,hz,hb⟩ := hh
  refine ⟨_,⟨(z,w,0),⟨hz,rfl⟩,rfl⟩,?_⟩
  simp only [Mark.world,Model.physical,placed,zero_mul,(F.panel m).E.rigid]
  linarith [sq_nonneg (radius μ)]

theorem Mark.distinct {i j : ι} (a : C.Mark (some i)) (b : C.Mark (some j))
    (hne : i ≠ j) (ht : τ ∈ UnitRange) : a.world τ ≠ b.world τ := by
  obtain ⟨A,hA,ha⟩ := a.tube ht
  obtain ⟨B,hB,hb⟩ := b.tube ht
  exact leaf_tubes (F.panel none).F.small F.far (F.clearance i j hne A hA B hB)
    (by linarith [sq_nonneg (radius μ)]) (by linarith [sq_nonneg (radius μ)])

theorem Mark.same_cell (a b : C.Mark m) (ht : τ ∈ UnitRange)
    (h : a.world τ = b.world τ) : ∀ u ∈ Icc τ (1:ℝ), a.world u = b.world u := by
  let M := F.panel m
  have he := M.E.injective h
  have hh := M.F.trace_monotone (C.fixed_bridge m) a.material b.material M.positive ht he
  exact fun u hu => congrArg M.E.f (hh.2 u hu)

theorem Mark.neighbor {i : ι} (a : C.Mark none) (b : C.Mark (some i))
    (ht : τ ∈ Ico (0:ℝ) 1) (h : a.world τ = b.world τ) : ∀ u, a.world u = b.world u := by
  have he := congrArg (F.proj i) h
  unfold world at he
  rw [F.rootBasis,F.leafBasis] at he
  obtain ⟨ha,hb,_⟩ := (F.panel none).F.meeting (F.panel (some i)).F
    (F.panel none).size (F.panel (some i)).size (F.angle i) (F.droot i) (F.dleaf i)
    a.material b.material ht he
  intro u
  unfold world localAt at h ⊢
  rw [ha,hb] at h ⊢
  exact h

theorem Mark.monotone (a : C.Mark m) (b : C.Mark n)
    (ht : τ ∈ UnitRange) (h : a.world τ = b.world τ) :
    ∀ u ∈ Icc τ (1:ℝ), a.world u = b.world u := by
  rcases ht.2.eq_or_lt with he|he
  · subst τ
    intro u hu
    rwa [le_antisymm hu.2 hu.1]
  cases m <;> cases n
  · exact a.same_cell b ht h
  · exact fun u _ => a.neighbor b ⟨ht.1,he⟩ h u
  · exact fun u _ => (b.neighbor a ⟨ht.1,he⟩ h.symm u).symm
  · rename_i i j
    by_cases hij : i = j
    · subst j
      exact a.same_cell b ht h
    exact (a.distinct b hij ht h).elim

theorem Mark.original (a : C.Mark m) (b : C.Mark n)
    (ht : τ ∈ UnitRange) (h : a.world τ = b.world τ) :
    (F.panel m).physical a.pos = (F.panel n).physical b.pos := by
  rw [← a.at_one,← b.at_one]
  exact a.monotone b ht h 1 ⟨ht.2,le_rfl⟩

theorem starts_on_skin (C : Cuts F) :
    F.skin = {R | ∃ m, ∃ a : C.Mark m, a.world 1 = R} := by
  ext R
  constructor
  · intro h
    obtain ⟨m,P,hp,rfl⟩ := mem_iUnion.mp h
    obtain ⟨a,rfl⟩ := C.has_mark hp
    exact ⟨m,a,a.at_one⟩
  · rintro ⟨m,a,rfl⟩
    exact mem_iUnion.mpr ⟨m,a.pos,a.exterior,a.at_one.symm⟩

end Cuts
end
end SaddleShell
