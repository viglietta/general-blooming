import ShellNetStable

namespace SaddleShell
noncomputable section
open Set Real Relation

variable {ι : Type*} {H : Ports ι} {μ : ℝ} {F : Family H μ}
    {C : Cuts F} {A : Axes F} {i : ι} {m n : Option ι}

namespace Cuts
variable {a : C.Mark m} {b : C.Mark n} {l : Label F m} {k : Label F n}

theorem Mark.held_of_fixed (a : C.Mark m)
    (h : a.localAt 0 = placed (F.panel m).t a.pos) : a.held := by
  by_cases hm : a.mode = none
  · exact .inl hm
  have hh := a.opened_height hm
  unfold height at hh
  rw [h] at hh
  exact .inr ((mul_eq_zero.mp (show a.pos.2.2*(F.panel m).t = 0 from hh)).resolve_right
    (F.panel m).positive.ne')

theorem Mark.leaf_endpoint (a : C.Mark (some i)) (h : a.held) :
    a.pos.2.2 = 0 ∨ a.pos.2.2 = 1 := by
  rcases h with h|h
  · have hm := a.material
    rw [h] at hm
    rcases hm with ⟨_,he⟩|⟨j,hj,_⟩
    · exact he
    · contradiction
  · exact .inl h

theorem Mark.cross (a : C.Mark none) (b : C.Mark (some i))
    (h : a.world 0 = b.world 0) :
    a.held ∧ b.held ∧ a.pos.2.2 = b.pos.2.2 ∧
    (F.panel none).physical a.pos = (F.panel (some i)).physical b.pos := by
  have he := congrArg (F.proj i) h
  unfold world at he
  rw [F.rootBasis,F.leafBasis] at he
  obtain ⟨ha,hb,_,_,hp⟩ := (F.panel none).F.meeting (F.panel (some i)).F
    (F.panel none).size (F.panel (some i)).size (F.angle i) (F.droot i) (F.dleaf i)
    a.material b.material (show (0:ℝ) ∈ Ico (0:ℝ) 1 from ⟨le_rfl,zero_lt_one⟩) he
  exact ⟨a.held_of_fixed (ha 0),b.held_of_fixed (hb 0),hp,
    a.original b ⟨le_rfl,zero_le_one⟩ h⟩

theorem bridge_bases {a : C.Mark none} {b : C.Mark (some i)}
    (h : a.world 0 = b.world 0) :
    C.SameCopy ((F.panel none).physical a.pos)
      (baseId F none a.pos.2.2) (baseId F (some i) b.pos.2.2) := by
  obtain ⟨_,hb,hp,he⟩ := a.cross b h
  have hq := b.leaf_endpoint hb
  rw [hp]
  have ha' := (C.base_lies (m := none) hq).mpr
    ⟨a.pos,a.exterior.1,hp,rfl⟩
  have hb' := (C.base_lies (m := some i) hq).mpr ⟨b.pos,b.exterior.1,rfl,he.symm⟩
  apply C.same_symm
  refine C.identified hb' ha' ?_ ?_
  · rcases hq with hh|hh <;> simp [baseId,hh,rootId]
  · rcases hq with hh|hh <;> simp [baseId,hh,parent,rootId]

theorem adjacent_chain {a : C.Mark none} {b : C.Mark (some i)}
    {l : Label F none} {k : Label F (some i)}
    (ha : a.on l) (hb : b.on k) (he : a.world 0 = b.world 0) :
    C.SameCopy ((F.panel none).physical a.pos) ⟨none,l⟩ ⟨some i,k⟩ := by
  obtain ⟨h1,h2,hp,hq⟩ := a.cross b he
  have h := b.leaf_endpoint h2
  have hx := link_base ha h1 (by rw [hp]; exact h)
  have hy := link_base hb h2 h
  rw [← hq] at hy
  exact (hx.trans (bridge_bases he)).trans (C.same_symm hy)

theorem opened_iff (ha : a.on l) (hb : b.on k) :
    a.world 0 = b.world 0 ↔
      (F.panel m).physical a.pos = (F.panel n).physical b.pos ∧
      C.SameCopy ((F.panel m).physical a.pos) ⟨m,l⟩ ⟨n,k⟩ := by
  constructor
  · intro he
    have hp := a.original b ⟨le_rfl,zero_le_one⟩ he
    refine ⟨hp,?_⟩
    cases m <;> cases n
    · exact same_panel_chain ha hb he
    · exact adjacent_chain ha hb he
    · rw [hp]
      exact C.same_symm (adjacent_chain hb ha he.symm)
    · rename_i i j
      by_cases h : i = j
      · subst j
        exact same_panel_chain ha hb he
      exact (a.distinct b h ⟨le_rfl,zero_le_one⟩ he).elim
  · rintro ⟨he,h⟩
    exact chain_open ha hb h he

end Cuts

namespace Axes
variable (A : Axes F)

theorem bridge_preserved (a : C.Mark none) (b : C.Mark (some i)) (h : a.world 0 = b.world 0)
    (φ : ℝ) : a.world 0 = A.swing b φ := by
  obtain ⟨_,hb,_,he⟩ := a.cross b h
  obtain ⟨_,hs,_⟩ := F.contact_data a.exterior.1 b.exterior.1 he
  have hc : F.proj i (b.world 0) =
      inLeaf (F.φ i) (b.pos.2.2 * F.dy i) (b.pos.2.2 * (F.panel (some i)).t) := by
    rw [b.stationary hb,Model.physical,F.leafBasis]
    have hsl := hs.2
    have hd := F.dleaf i
    simp only [placed,sectionAt,Family.dy]
    congr 1
    unfold Side.slack at hsl ⊢
    linarith [congrArg (fun z => b.pos.2.2*z) hd]
  rw [h]
  by_cases hr : b.Rear
  · obtain ⟨_,h1⟩ := b.rear_state hr
    rw [h1,one_mul,one_mul] at hc
    have hh : F.proj i (b.world 0) = (F.dx i,(F.panel none).t) :=
      hc.trans (miter (F.angle i) _ _)
    simp only [swing,hr,ite_true,A.rotate_center hh]
  · have h0 : b.pos.2.2 = 0 := by
      rcases b.leaf_endpoint hb with hz|hz
      · exact hz
      have hm := hb.resolve_right (by rw [hz]; exact one_ne_zero)
      exact (hr (by simp [Cuts.Mark.Rear,Cuts.Mark.height,Cuts.Mark.localAt,hm,
        Panel.trace,placed,hz])).elim
    have hh : F.proj i (b.world 0) = (0,0) := by simpa [h0,inLeaf] using hc
    simp only [swing,hr,ite_false,A.rotate_center hh]

theorem preserves (a : C.Mark m) (b : C.Mark n)
    (h : a.world 0 = b.world 0) (α : ι → ℝ) :
    A.carry α a = A.carry α b := by
  cases m <;> cases n
  · exact h
  · exact A.bridge_preserved a b h _
  · exact (A.bridge_preserved b a h.symm _).symm
  · rename_i i j
    by_cases he : i = j
    · subst j
      have hφ : F.φ i ∈ Icc (4*π/9) π :=
        ⟨(F.angle i).1,by linarith [(F.angle i).2,pi_pos]⟩
      exact A.same_leaf a b hφ (by rw [A.swing_start,A.swing_start,h]) _
    exact (a.distinct b he ⟨le_rfl,zero_le_one⟩ h).elim

end Axes

theorem Docking.net_exact (B : Docking A C) (safe : A.Safe C (fun _ => π))
    {a : C.Mark m} {b : C.Mark n} {l : Cuts.Label F m} {k : Cuts.Label F n}
    (ha : a.on l) (hb : b.on k) :
    B.net a = B.net b ↔
      (F.panel m).physical a.pos = (F.panel n).physical b.pos ∧
      C.SameCopy ((F.panel m).physical a.pos) ⟨m,l⟩ ⟨n,k⟩ := by
  rw [← Cuts.opened_iff ha hb,net,net,B.release_contact a b ⟨by norm_num,le_rfl⟩]
  constructor
  · intro h
    have hh := A.co_contact safe a b h F.φ
    simpa only [A.carry_initial] using hh
  · exact fun h => A.preserves a b h _

theorem Motion.exact_contact {B : Docking A C} (M : Motion B) {u : ℝ}
    (hu : u ∈ Ioc (0:ℝ) 4)
    {a : C.Mark m} {b : C.Mark n} {l : Cuts.Label F m} {k : Cuts.Label F n}
    (ha : a.on l) (hb : b.on k) :
    M.move a u = M.move b u ↔
      (F.panel m).physical a.pos = (F.panel n).physical b.pos ∧
      C.SameCopy ((F.panel m).physical a.pos) ⟨m,l⟩ ⟨n,k⟩ :=
  (M.contacts a b u hu).trans (Cuts.opened_iff ha hb)

end
end SaddleShell
