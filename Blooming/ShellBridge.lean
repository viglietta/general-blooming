import ShellLanding

namespace SaddleShell
noncomputable section
open Set Real

variable {ι : Type*} {H : Ports ι} {μ u : ℝ} {F : Family H μ}
    {C : Cuts F} {A : Axes F} {i : ι} {m n : Option ι} {P Q : Point}

namespace Docking
variable (B : Docking A C)

theorem sloping_data (b : C.Mark none)
    (h : Dock.sloping C.line.shift F.rootT (B.coord b)) :
    OnSide (F.panel none).K C.bridge b.pos.1 b.pos.2.1 b.pos.2.2 ∧
    b.mode = none ∧ b.pos.2.2 ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨p,hp,_,hv⟩ := h
  have ht : 0 < F.rootT := (F.panel none).positive
  have h0 : b.height = p*F.rootT := (B.root_height b).symm.trans hv
  obtain ⟨hs,he⟩ := b.on_bridge ((mul_pos hp.1 ht).trans_eq h0.symm).ne'
    (h0.trans_lt (mul_lt_of_lt_one_left ht hp.2)).ne
  have h1 := (B.strip_coord b he hs).2
  have h2 := mul_right_cancel₀ ht.ne' (h1.symm.trans hv)
  exact ⟨hs,he,by rw [h2]; exact hp⟩

theorem flat_strip (b : C.Mark none)
    (h : Dock.sloping C.line.shift F.rootT (B.coord b)) :
    Dock.last C.line.shift F.rootT (B.coord b) 2 =
      B.frame ((F.panel none).E.f (pose C.line F.rootT 0 b.pos)) := by
  obtain ⟨hs,he,hp⟩ := B.sloping_data b h
  obtain ⟨hx,hv⟩ := B.strip_coord b he hs
  rw [Dock.strip (F.panel none).positive ⟨hp.1.le,hp.2.le⟩ hx hv,
    (bridge_ends _ _ _ 0).2.2.2,B.root,B.root_coord,span_gain]
  have hh : C.line.slack b.pos.1 b.pos.2.1 b.pos.2.2 = 0 := hs.2
  unfold Side.slack at hh
  simp only [bridgeCoordinates,Cuts.Mark.localAt,he,Panel.trace,placed,pose,push,
    excess,Prod.mk.injEq]
  refine ⟨?_,by ring,by ring⟩
  linear_combination hh - b.pos.2.2*gain C.line.shift F.rootT 0*C.line.unit

theorem root_clear (a b : C.Mark none) (ha : Dock.front C.line.shift F.rootT (B.coord a))
    (hb : Dock.sloping C.line.shift F.rootT (B.coord b)) :
    B.coord a ≠ Dock.last C.line.shift F.rootT (B.coord b) 2 := by
  intro he
  obtain ⟨hs,_,hp⟩ := B.sloping_data b hb
  rw [B.flat_strip b hb] at he
  have h : a.localAt 0 = pose C.line F.rootT 0 b.pos :=
    (F.panel none).E.injective (B.frame.injective he)
  have hm := a.material
  unfold Cuts.Mark.localAt at h
  cases h1 : a.mode <;> rw [h1] at h hm
  · have hz : a.height = 0 := (B.root_height a).symm.trans ha.1
    unfold Cuts.Mark.height Cuts.Mark.localAt at hz
    rw [h1] at hz
    have h0 := (mul_eq_zero.mp (show a.pos.2.2*F.rootT = 0 from hz)).resolve_right
      (F.panel none).positive.ne'
    have hi := a.exterior.1
    have hc : (a.pos.1,a.pos.2.1,a.pos.2.2) ∈ cell (F.panel none).K := hi
    rw [h0] at hc
    change (a.pos.1,a.pos.2.1,a.pos.2.2*F.rootT) = _ at h
    rw [h0,zero_mul] at h
    have hx := (pose_bases hs (C.outward none _ C.legal) (F.panel none).positive
      (show (0:ℝ) ∈ Ico (0:ℝ) 1 from ⟨le_rfl,zero_lt_one⟩)).2 hc h.symm
    exact hp.1.ne' hx.1
  · rename_i j
    have hne : j ≠ C.bridge := fun h => hm.2.2 (congrArg some h.symm)
    have hxy := congrArg (fun X : Point => (X.1,X.2.1)) h
    have hh := (F.panel none).F.opening hne hm.1 hs hm.2.1 (C.outward none _ C.legal)
      (F.panel none).positive (show (0:ℝ) ∈ Ico (0:ℝ) 1 from ⟨le_rfl,zero_lt_one⟩)
      (.inl rfl) hxy
    exact hp.1.ne' hh.2.1

theorem front_clear (a : C.Mark m) (b : C.Mark n)
    (ha : Dock.front C.line.shift F.rootT (B.coord a))
    (hb : Dock.sloping C.line.shift F.rootT (B.coord b)) :
    B.coord a ≠ Dock.last C.line.shift F.rootT (B.coord b) 2 := by
  cases n with
  | some i =>
    obtain ⟨p,hp,_,hv⟩ := hb
    have ht : 0 < F.rootT := (F.panel none).positive
    by_cases hr : b.Rear
    · exact ((mul_lt_of_lt_one_left ht hp.2).ne (hv.symm.trans ((B.blade_height b).1 hr))).elim
    exact ((mul_pos hp.1 ht).ne' (hv.symm.trans ((B.blade_height b).2 hr))).elim
  | none =>
    cases m with
    | none => exact B.root_clear a b ha hb
    | some i =>
      obtain ⟨p,hp,hx,hv⟩ := hb
      rw [Dock.strip (F.panel none).positive ⟨hp.1.le,hp.2.le⟩ hx hv,
        (bridge_ends _ _ p 0).2.2.2]
      intro he
      have hh := B.blade_away a
      have hl : 0 < spanLen C.line.shift F.rootT := by
        have ht : 0 < F.rootT := (F.panel none).positive
        unfold spanLen
        positivity
      exact (hh.trans (mul_pos hp.1 hl)).ne (congrArg Prod.fst he)

def releaseAt (a : C.Mark m) (u : ℝ) : Point :=
  B.frame.symm (Dock.last C.line.shift F.rootT (B.coord a) u)

theorem release_cont (a : C.Mark m) : Continuous (B.releaseAt a) :=
  B.frame.symm.continuous.comp (Dock.cont (C.outward none _ C.legal) _ _)

@[simp] theorem release_start (a : C.Mark m) :
    B.releaseAt a 0 = A.carry (fun _ => π) a := by
  rw [releaseAt,(Dock.endpoints (F.panel none).positive (B.admissible a)).1,coord]
  simp

theorem release_flat (a : C.Mark m) : (B.frame (B.releaseAt a 2)).2.1 = 0 := by
  rw [releaseAt,Homeomorph.apply_symm_apply]
  exact (Dock.endpoints (F.panel none).positive (B.admissible a)).2

theorem release_contact (a : C.Mark m) (b : C.Mark n) (hu : u ∈ Icc (0:ℝ) 2) :
    B.releaseAt a u = B.releaseAt b u ↔
      A.carry (fun _ => π) a = A.carry (fun _ => π) b := by
  constructor
  · intro h
    exact B.frame.injective (Dock.injective (C.outward none _ C.legal)
      (F.panel none).positive hu (B.admissible a) (B.admissible b)
      (B.front_clear a b) (B.front_clear b a) (B.frame.symm.injective h))
  · intro h
    simp only [releaseAt,coord,h]

end Docking
end
end SaddleShell
