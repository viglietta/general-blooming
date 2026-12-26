import Anchored
namespace FreeNet.Fitted
noncomputable section
open SaddleShell Set Real

variable {E V : Type} [Fintype E] [Fintype V]
variable {G : Network E V} {j₀ : V} {a : E → Bool}
variable {H : Ports (Pin E V)} {μ : ℝ} {F : Family H μ} {C : Cuts F}
variable (B : Fitted G j₀ a C) (D : Attach C)

theorem finish_point {i : Pin E V} (p : C.Mark (some i)) (hp : p.on .front)
    {r z : ℝ} (he : (axisFrame i).basis p.home = radial (F.φ i) r z) :
    (axisFrame i).basis ((B.dock D).net p) = radial π r z := by
  have h := p.on_front hp
  rw [Docking.net,Docking.releaseAt,Dock.fixed ((B.dock D).coord_front p h)]
  simp only [Docking.coord,Homeomorph.symm_apply_apply,Axes.carry,Axes.swing,
    p.not_rear h,ite_false,p.stationary (Or.inl hp.1)]
  change (B.axes.basis i) (B.axes.rotate i 0 0 π p.home) = _
  change (B.axes.basis i) _ = _ at he
  rw [Axes.rotate,Homeomorph.apply_symm_apply,he,radial_turn,add_sub_cancel]

theorem recover (M : FrontMotion (B.dock D)) (h : RootFixed C M.move) :
    Nonempty (Planes B M.move) := by
  choose p hp r z hr he using B.tip_at
  refine ⟨{
    pose := fun i t => extrapolate (r i) ((axisFrame i).basis (M.move (p i) t))
    rigid := ?_
    cont := ?_
    start := ?_
    finish := ?_
    realizes := ?_ }⟩
  · intro i t ht
    exact scale_norm (hr i) (B.invariants M h (p i) (hp i) (he i) ht).2
  · intro i u v
    have g := (axisFrame i).basis.continuous.comp (M.continuous (p i))
    unfold extrapolate
    exact (continuous_const.mul g.fst).prodMk
      ((continuous_const.mul g.snd.fst).prodMk continuous_const)
  · intro i
    rw [M.start]
    exact (congrArg (extrapolate (r i)) (he i)).trans (radial_ext (hr i) _ _)
  · intro i
    rw [M.finish,B.finish_point D _ (hp i) (he i),radial_ext (hr i)]
  · intro i q hq u w eq t ht
    have h1 := B.invariants M h (p i) (hp i) (he i) ht
    have h2 := B.invariants M h q hq eq ht
    refine line_unique (β := F.φ i) (hr i) h1.1 h2.1 h1.2 h2.2 ?_
    rw [← he i,← eq,(axisFrame i).rigid,(axisFrame i).rigid]
    exact M.rigid (hp i) hq t ht

theorem rooted_iff (hs : ∀ j, (G.gate j).simple) (hp : G.protectedOR)
    (ha : G.legal a) :
    (∃ M : Motion (B.dock D), RootFixed C M.move) ↔
      Relation.ReflTransGen (Flip G.legal) a (fun _ => true) := by
  constructor
  · rintro ⟨M,h⟩
    exact (B.iff_motion D hs hp ha).mp ⟨M,B.recover D (restrictFront M) h⟩
  · intro run
    obtain ⟨S⟩ := B.schedule hs hp ha run
    exact ⟨S.motion (B.dock D),root_stays S D⟩

#print axioms FreeNet.Fitted.rooted_iff
end
end FreeNet.Fitted
