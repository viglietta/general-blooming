import TracePlanes

namespace FreeNet
noncomputable section
open SaddleKin SaddleShell Real Set

variable {E V : Type} [Fintype E] [Fintype V]
variable {G : Network E V} {j₀ : V} {a : E → Bool}
variable {H : Ports (Pin E V)} {μ : ℝ} {F : Family H μ} {C : Cuts F}

def stage (t : ℝ) := max 0 (min 1 (t-1))
theorem pre {t : ℝ} (h : t ≤ 1) : stage t = 0 :=
  max_eq_left (min_le_of_right_le (by linarith))
theorem active {t : ℝ} (h : 1 ≤ t) (h' : t ≤ 2) : stage t = t-1 := by
  rw [stage,min_eq_right (by linarith),max_eq_right (by linarith)]
theorem post {t : ℝ} (h : 2 ≤ t) : stage t = 1 := by
  rw [stage,min_eq_left (by linarith),max_eq_right zero_le_one]

namespace Fitted
variable (B : Fitted G j₀ a C) (D : Attach C) (S : Schedule B.axes C)

theorem panel_motion (i : Pin E V) (p : C.Mark (some i)) (hp : p.on .front) (t : ℝ) :
    S.bloom (B.dock D) p t =
      B.axes.rotate i 0 0 (S.θ (stage t) i) ((F.panel (some i)).physical p.pos) := by
  have h0 := p.on_front hp
  have h1 := p.not_rear h0
  have hf := p.stationary (Or.inl hp.1)
  unfold Schedule.bloom
  split
  · rename_i ht
    unfold Schedule.run
    split
    · rename_i hu
      rw [pre hu,S.start,Axes.rotate_start,p.fixed_at_zero hp.2,p.at_one]
    · rename_i hu
      rw [active (not_le.mp hu).le ht]
      simp only [Axes.carry,Axes.swing,h1,ite_false,hf]
  · rename_i hu
    rw [post (not_le.mp hu).le,S.finish,Docking.releaseAt,Dock.fixed ((B.dock D).coord_front p h0)]
    simp only [Docking.coord,Homeomorph.symm_apply_apply,Axes.carry,Axes.swing,h1,ite_false,hf]

def planes : Planes B (S.bloom (B.dock D)) where
  pose i t := radial (S.θ (stage t) i)
  rigid _ _ _ := radial_plane _
  cont i r z := by
    have h : Continuous (fun t => S.θ (stage t) i) :=
      (S.cont i).comp (by unfold stage; fun_prop)
    unfold radial
    fun_prop
  start _ := by rw [pre (by norm_num : (0:ℝ) ≤ 1),S.start]
  finish _ := by rw [post (by norm_num : (2:ℝ) ≤ 4),S.finish]
  realizes := by
    intro i p hp r z he t ht
    rw [B.panel_motion D S i p hp t]
    change (B.axes.basis i) (B.axes.rotate i 0 0 _ _) = _
    rw [Axes.rotate,Homeomorph.apply_symm_apply]
    change (B.axes.basis i) _ = _ at he
    rw [he,radial_turn,add_sub_cancel]

theorem apart (hs : ∀ j, (G.gate j).simple) (ha : G.legal a)
    (M : Motion (B.dock D)) : Apart G j₀ a C M.move := by
  intro i j ne p q y z u w hp hq hi hj t ht he
  have init := (endpoints G j₀ hs ha).1.1.2.2 i j y z u w ne
    (interior_subset hi) (interior_subset hj)
  have e := hp.2.symm.trans ((M.safe p q t ht he).trans hq.2)
  exact init (congrArg SaddleKin.Frame.xyz e)

theorem iff_motion (hs : ∀ j, (G.gate j).simple) (hp : G.protectedOR)
    (ha : G.legal a) :
    (∃ M : Motion (B.dock D), Nonempty (Planes B M.move)) ↔
      Relation.ReflTransGen (Flip G.legal) a (fun _ => true) := by
  constructor
  · rintro ⟨M,⟨P⟩⟩
    exact P.necessary hs ha (B.apart D hs ha M)
  · intro run
    obtain ⟨T⟩ := B.schedule hs hp ha run
    exact ⟨T.motion (B.dock D),⟨B.planes D T⟩⟩

include D in
theorem iff_relaxed (hs : ∀ j, (G.gate j).simple) (hp : G.protectedOR)
    (ha : G.legal a) :
    (∃ m : Run C, Nonempty (Planes B m) ∧ Apart G j₀ a C m) ↔
      Relation.ReflTransGen (Flip G.legal) a (fun _ => true) := by
  constructor
  · rintro ⟨m,⟨P⟩,no⟩
    exact P.necessary hs ha no
  · intro run
    obtain ⟨M,h⟩ := (B.iff_motion D hs hp ha).mpr run
    exact ⟨M.move,h,B.apart D hs ha M⟩

end Fitted
#print axioms FreeNet.Fitted.iff_motion
#print axioms FreeNet.Fitted.iff_relaxed
end
end FreeNet
