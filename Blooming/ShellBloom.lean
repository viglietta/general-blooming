import ShellBridge

namespace SaddleShell
noncomputable section
open Set Real

variable {ι : Type*} {H : Ports ι} {μ : ℝ} {F : Family H μ}
    {C : Cuts F} {A : Axes F} {i : ι} {m n : Option ι} {u : ℝ}

namespace Cuts

inductive Label (F : Family H μ) (m : Option ι)
  | front
  | rear
  | side (j : Fin ((F.panel m).n+1)) (h : ¬ F.joinedSide m j)

def Mark.on (a : C.Mark m) : Label F m → Prop
  | .front => a.mode = none ∧ a.pos.2.2 = 0
  | .rear => a.mode = none ∧ a.pos.2.2 = 1
  | .side j _ => OnSide (F.panel m).K j a.pos.1 a.pos.2.1 a.pos.2.2 ∧
      ((C.fixed m = some j ∧ a.mode = none) ∨ (C.fixed m ≠ some j ∧ a.mode = some j))

theorem moving_side (_C : Cuts F) {j : Fin ((F.panel m).n+1)}
    (h : 0 < ((F.panel m).K j).shift) : ¬ F.joinedSide m j := by
  intro hh
  cases m with
  | none =>
    obtain ⟨i,rfl⟩ := hh
    have he : -((F.panel none).K (F.root i)).shift = F.dx i := F.droot i
    linarith [(F.dx_bounds i).1,sq_nonneg (μ^10)]
  | some i =>
    change F.blade i = j at hh
    subst j
    have he : -((F.panel (some i)).K (F.blade i)).shift = F.dy i := F.dleaf i
    linarith [(F.dy_bounds i).1,sq_nonneg (μ^10)]

theorem Mark.label (a : C.Mark m) : ∃ l, a.on l := by
  have hm := a.material
  cases h : a.mode <;> rw [h] at hm
  · rcases hm with ⟨_,h0|h1⟩|⟨j,hj,hs⟩
    · exact ⟨.front,h,h0⟩
    · exact ⟨.rear,h,h1⟩
    · exact ⟨.side j (C.moving_side (C.fixed_bridge m j hj).1),hs,.inl ⟨hj,h⟩⟩
  · rename_i j
    exact ⟨.side j (C.moving_side hm.2.1),hm.1,.inr ⟨hm.2.2,h⟩⟩

def Mark.held (a : C.Mark m) := a.mode = none ∨ a.pos.2.2 = 0

theorem Mark.stationary (a : C.Mark m) (h : a.held) : a.world 0 = (F.panel m).physical a.pos := by
  rcases h with h|h
  · simp [world,localAt,h,Panel.trace,Model.physical]
  · rw [a.fixed_at_zero h,a.at_one]

theorem Mark.on_front (a : C.Mark m) (h : a.on .front) : a.height = 0 := by
  simp [height,localAt,h.1,Panel.trace,placed,h.2]

theorem Mark.on_back (a : C.Mark m) (h : a.on .rear) : a.Rear := by
  simp [Rear,height,localAt,h.1,Panel.trace,placed,h.2]

theorem Mark.opened_height (a : C.Mark m) (h : a.mode ≠ none) : a.height = 0 := by
  cases he : a.mode
  · contradiction
  · simp [height,localAt,he,Panel.trace,pose]

theorem Mark.not_rear (a : C.Mark m) (h : a.height = 0) : ¬ a.Rear := by
  unfold Rear
  rw [h]
  exact (F.panel m).positive.ne

theorem Mark.rigidity_key {l : Label F m} {a b : C.Mark m} (ha : a.on l) (hb : b.on l) :
    a.mode = b.mode ∧ (m = none ∨ (a.Rear ↔ b.Rear)) := by
  cases l with
  | front =>
    exact ⟨ha.1.trans hb.1.symm,.inr (iff_of_false (a.not_rear (a.on_front ha))
      (b.not_rear (b.on_front hb)))⟩
  | rear => exact ⟨ha.1.trans hb.1.symm,.inr (iff_of_true (a.on_back ha) (b.on_back hb))⟩
  | side j _ =>
    rcases ha.2 with ⟨hh,he⟩|⟨hh,he⟩
    · have hf := (hb.2.resolve_right (fun h => h.1 hh)).2
      refine ⟨he.trans hf.symm,.inl ?_⟩
      cases m <;> first | rfl | contradiction
    · have hf := (hb.2.resolve_left (fun h => hh h.1)).2
      exact ⟨he.trans hf.symm,.inr (iff_of_false
        (a.not_rear (a.opened_height (by rw [he]; simp)))
        (b.not_rear (b.opened_height (by rw [hf]; simp))))⟩

end Cuts

namespace Docking
variable (B : Docking A C)

theorem coord_front (a : C.Mark m) (h : a.height = 0) : (B.coord a).2.1 = 0 := by
  cases m with
  | none => exact (B.root_height a).trans h
  | some i => exact (B.blade_height a).2 (a.not_rear h)

theorem coord_back (a : C.Mark m) (h : a.Rear) : (B.coord a).2.1 = F.rootT := by
  cases m with
  | none => exact (B.root_height a).trans h
  | some i => exact (B.blade_height a).1 h

theorem final_rigid {l : Cuts.Label F m} {a b : C.Mark m}
    (ha : a.on l) (hb : b.on l) (u : ℝ) :
    sqDist (B.releaseAt a u) (B.releaseAt b u) =
      sqDist (a.world 1) (b.world 1) := by
  obtain ⟨hm,hl⟩ := Cuts.Mark.rigidity_key ha hb
  rw [← A.co_rigid (fun _ => π) a b hm hl,← B.isometry,← B.isometry
    (A.carry (fun _ => π) a) (A.carry (fun _ => π) b)]
  simp only [releaseAt,Homeomorph.apply_symm_apply]
  change _ = sqDist (B.coord a) (B.coord b)
  have hs := C.outward none _ C.legal
  have ht := (F.panel none).positive
  cases l with
  | front =>
    rw [Dock.fixed (B.coord_front a (a.on_front ha)),Dock.fixed (B.coord_front b (b.on_front hb))]
  | rear =>
    exact Dock.rigid_rear hs ht (B.coord_back a (a.on_back ha))
      (B.coord_back b (b.on_back hb)) u
  | side j _ =>
    rcases ha.2 with ⟨h,he⟩|⟨_,he⟩
    · cases m with
      | some i => contradiction
      | none =>
        have hj : C.bridge = j := Option.some.inj h
        subst j
        obtain ⟨hx,hv⟩ := B.strip_coord a he ha.1
        obtain ⟨hy,hw⟩ := B.strip_coord b (hm.symm.trans he) hb.1
        exact Dock.rigid_strip hs ht ha.1.1.1 hb.1.1.1 hx hv hy hw u
    · have hh : a.mode ≠ none := by rw [he]; simp
      rw [Dock.fixed (B.coord_front a (a.opened_height hh)),
        Dock.fixed (B.coord_front b (b.opened_height (hm ▸ hh)))]

end Docking

end
end SaddleShell
