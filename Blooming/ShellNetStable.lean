import ShellNetGeometry

namespace SaddleShell
noncomputable section
open Set Relation

variable {ι : Type*} {H : Ports ι} {μ : ℝ} {F : Family H μ}
    {C : Cuts F} {i : ι} {m n : Option ι} {R : Point}

namespace Cuts
variable (C)

def Stable (R : Point) (d : Id F) : Prop :=
  ∀ a : C.Mark d.1, a.on d.2 → (F.panel d.1).physical a.pos = R → a.held

theorem parent_fixed (R : Point) (d : Id F) : C.Stable R (C.parent d) := by
  rcases d with ⟨_|i,l⟩ <;> cases l <;> intro b hb _
  · exact .inl hb.1
  · exact .inl ((hb.2.resolve_right (fun hh => hh.1 rfl)).2)
  · exact .inl hb.1
  · exact .inl hb.1
  · exact .inl hb.1
  · exact .inl hb.1

theorem child_fixed (d : Id F) (hp : C.Lies R (C.parent d)) : C.Stable R d := by
  rcases d with ⟨m,l⟩
  cases l with
  | front => exact fun _ ha _ => .inl ha.1
  | rear => exact fun _ ha _ => .inl ha.1
  | side j hj =>
    intro a _ he
    obtain ⟨b,hb,h⟩ := hp
    have hpos : a.pos = b.pos := (F.panel m).physical_inj (he.trans h.symm)
    exact .inr (by rw [hpos]; exact hb.2)

theorem direct_fixed {d e : Id F} (h : C.HingeAt R d e) : C.Stable R d ∧ C.Stable R e := by
  obtain ⟨h,hd,he⟩ := h
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact ⟨C.child_fixed d he,C.parent_fixed R d⟩
  · exact ⟨C.parent_fixed R e,C.child_fixed e hd⟩

theorem chain_fixed {d e : Id F} (h : C.SameCopy R d e) :
    d = e ∨ (C.Stable R d ∧ C.Stable R e) := by
  induction h with
  | refl => exact .inl rfl
  | tail _ hg ih =>
    have hh := C.direct_fixed hg
    rcases ih with he|hs
    · exact .inr ⟨he.symm ▸ hh.1,hh.2⟩
    · exact .inr ⟨hs.1,hh.2⟩

variable {C} {a : C.Mark m} {b : C.Mark n} {l : Label F m} {k : Label F n}

theorem label_equal (ha : a.on l) (hb : b.on k)
    (h : (⟨m,l⟩ : Id F) = ⟨n,k⟩)
    (he : (F.panel m).physical a.pos = (F.panel n).physical b.pos) :
    m = n ∧ a.world 0 = b.world 0 := by
  cases h
  obtain ⟨hm,_⟩ := Mark.rigidity_key ha hb
  have hp := (F.panel m).physical_inj he
  exact ⟨rfl,by simp only [Mark.world,Mark.localAt,hm,hp]⟩

theorem chain_open (ha : a.on l) (hb : b.on k)
    (h : C.SameCopy ((F.panel m).physical a.pos) ⟨m,l⟩ ⟨n,k⟩)
    (he : (F.panel m).physical a.pos = (F.panel n).physical b.pos) :
    a.world 0 = b.world 0 := by
  rcases C.chain_fixed h with h'|⟨h1,h2⟩
  · exact (label_equal ha hb h' he).2
  · exact (a.stationary (h1 a ha rfl)).trans (he.trans (b.stationary (h2 b hb he.symm)).symm)

theorem side_front_link (a : C.Mark m) (j : Fin ((F.panel m).n+1)) (hj : ¬ F.joinedSide m j)
    (h : a.on (.side j hj)) (hp : a.pos.2.2 = 0) :
    C.SameCopy ((F.panel m).physical a.pos) ⟨m,.side j hj⟩ ⟨m,.front⟩ := by
  obtain ⟨z,hz,he⟩ := C.front_mark a.exterior.1 hp
  exact C.identified ⟨a,h,rfl⟩ ⟨z,hz,congrArg (F.panel m).physical he⟩
    (by intro he'; cases he') rfl

theorem link_base (ha : a.on l) (held : a.held) (hp : a.pos.2.2 = 0 ∨ a.pos.2.2 = 1) :
    C.SameCopy ((F.panel m).physical a.pos) ⟨m,l⟩ (baseId F m a.pos.2.2) := by
  cases l with
  | front =>
    rw [ha.2,baseId,ite_eq_left rfl]
    exact .refl
  | rear =>
    rw [ha.2,baseId,ite_eq_right one_ne_zero]
    exact .refl
  | side j hj =>
    rcases hp with h0|h1
    · rw [h0,baseId,ite_eq_left rfl]
      exact side_front_link a j hj ha h0
    · have hm : a.mode = none := held.resolve_right (by rw [h1]; exact one_ne_zero)
      have hh := (ha.2.resolve_right (by rintro ⟨_,h⟩; rw [hm] at h; contradiction)).1
      cases m with
      | some i => contradiction
      | none =>
        have he : C.bridge = j := Option.some.inj hh
        subst j
        obtain ⟨z,hz,hz'⟩ := C.rear_mark a.exterior.1 h1
        rw [h1,baseId,ite_eq_right one_ne_zero]
        apply C.same_symm
        exact C.identified ⟨z,hz,congrArg (F.panel none).physical hz'⟩ ⟨a,ha,rfl⟩
          (by intro h; cases h) rfl

theorem mode_singleton {b : C.Mark m} {k : Label F m} (ha : a.on l) (hb : b.on k)
    (h : a.mode = b.mode) (hp : a.pos = b.pos)
    (hi : a.pos.2.2 ≠ 0) (hj : a.pos.2.2 ≠ 1 ∨ a.mode ≠ none) :
    l = k := by
  have noFront {c : C.Mark m} (he : a.pos = c.pos) (hc : c.on .front) : False :=
    hi (by rw [he]; exact hc.2)
  have noRear {c : C.Mark m} (he : a.pos = c.pos) (hm : a.mode = c.mode)
      (hc : c.on .rear) : False := by
    rcases hj with hn|hn
    · exact hn (by rw [he]; exact hc.2)
    exact hn (hm.trans hc.1)
  cases l with
  | front => exact (noFront rfl ha).elim
  | rear => exact (noRear rfl rfl ha).elim
  | side i _ =>
    cases k with
    | front => exact (noFront hp hb).elim
    | rear => exact (noRear hp h hb).elim
    | side j _ =>
      have he : i = j := by
        rcases ha.2 with ⟨h1,h2⟩|⟨h1,h2⟩ <;>
          rcases hb.2 with ⟨h3,h4⟩|⟨h3,h4⟩
        · exact Option.some.inj (h1.symm.trans h3)
        · rw [h2,h4] at h; contradiction
        · rw [h2,h4] at h; contradiction
        · exact Option.some.inj (h2.symm.trans (h.trans h4))
      subst j; rfl

theorem same_panel_chain {b : C.Mark m} {k : Label F m} (ha : a.on l) (hb : b.on k)
    (he : a.world 0 = b.world 0) :
    C.SameCopy ((F.panel m).physical a.pos) ⟨m,l⟩ ⟨m,k⟩ := by
  let M := F.panel m
  obtain ⟨hp,hm⟩ := M.F.trace_contact (C.fixed_bridge m) a.material b.material
    M.positive (show (0:ℝ) ∈ Ico (0:ℝ) 1 from ⟨le_rfl,zero_lt_one⟩) (M.E.injective he)
  by_cases hf : a.pos.2.2 = 0
  · have h1 := link_base ha (.inr hf) (.inl hf)
    have hf' : b.pos.2.2 = 0 := hp ▸ hf
    have h2 := link_base hb (.inr hf') (.inl hf')
    rw [← hp] at h2
    exact h1.trans (C.same_symm h2)
  have hm' := hm.resolve_right hf
  by_cases hr : a.pos.2.2 ≠ 1 ∨ a.mode ≠ none
  · rw [mode_singleton ha hb hm' hp hf hr]
    exact .refl
  push Not at hr
  have h1 := link_base ha (.inl hr.2) (.inr hr.1)
  have h2 := link_base hb (.inl (hm'.symm.trans hr.2)) (.inr (by rw [← hp]; exact hr.1))
  rw [← hp] at h2
  exact h1.trans (C.same_symm h2)

end Cuts
end
end SaddleShell
