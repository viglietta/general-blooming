import RootFrame

noncomputable section
namespace FreeNet
open SaddleShell Set

variable {ι : Type*} {H : Ports ι} {μ : ℝ} {F : Family H μ} {C : Cuts F}
    {A : Axes F} {W : Docking A C}

theorem root_net (W : Docking A C) (p : C.Mark none) (hp : p.on .front) :
    W.net p = p.home := by
  rw [Docking.net,Docking.releaseAt,Dock.fixed (W.coord_front p (p.on_front hp))]
  simp only [Docking.coord,Homeomorph.symm_apply_apply,Axes.carry]
  exact p.stationary (Or.inl hp.1)

namespace Cal
variable (K : Cal C) (M : FrontMotion W)
def sample (t : ℝ) (p : C.Mark none) := M.move p t
theorem fits {t : ℝ} (ht : t ∈ Icc (0:ℝ) 4) : preserves (sample M t) :=
  fun _ _ hp hq => M.rigid hp hq t ht

def normalized {m} (p : C.Mark m) (t : ℝ) :=
  K.align (sample M t) (M.move p t)

theorem at_end {m} (p : C.Mark m) : K.normalized M p 4 = W.net p := by
  unfold normalized
  rw [K.align_fixed (sample M 4) (fun q hq => (M.finish q).trans (root_net W q hq)),M.finish]

set_option maxHeartbeats 600000 in
def normalize : FrontMotion W where
  move := K.normalized M
  continuous p := K.continuous_align (sample M) M.continuous (M.continuous p)
  start p := (K.align_fixed (sample M 0) (fun q _ => M.start q) _).trans (M.start p)
  finish := K.at_end M

  rigid {m p q} hp hq t ht :=
    (K.align_rigid _ (fits M ht) _ _).trans (M.rigid hp hq t ht)

  retains p q hp hq he t ht := congrArg (K.align (sample M t)) (M.retains p q hp hq he t ht)

end Cal

namespace Fitted
variable {E V : Type} [Fintype E] [Fintype V] {G : Network E V} {j₀ : V} {a : E → Bool}
    {H : Ports (Pin E V)} {μ : ℝ} {F : Family H μ} {C : Cuts F}
    (B : Fitted G j₀ a C) (D : Attach C)

theorem front_necessary (M : FrontMotion (B.dock D)) (no : Apart G j₀ a C M.move)
    (hs : ∀ j, (G.gate j).simple) (ha : G.legal a) :
    Relation.ReflTransGen (Flip G.legal) a (fun _ => true) := by
  obtain ⟨K⟩ := calibration C
  let N := K.normalize M
  have root : RootFixed C N.move := by
    intro p h t ht
    exact K.align_root (Cal.sample M t) (Cal.fits M ht) p h
  obtain ⟨P⟩ := B.recover D N root
  apply P.necessary hs ha
  intro i j ne p q y z u w hp hq hi hj t ht he
  exact no i j ne p q y z u w hp hq hi hj t ht (K.align_inj _ (Cal.fits M ht) he)

theorem weak_iff (hs : ∀ j, (G.gate j).simple) (hp : G.protectedOR) (ha : G.legal a) :
    (∃ M : FrontMotion (B.dock D), Apart G j₀ a C M.move) ↔
      Relation.ReflTransGen (Flip G.legal) a (fun _ => true) := by
  constructor
  · rintro ⟨M,no⟩
    exact B.front_necessary D M no hs ha
  · intro run
    obtain ⟨M,_⟩ := (B.rooted_iff D hs hp ha).mpr run
    exact ⟨restrictFront M,B.apart D hs ha M⟩

theorem closed_iff (hs : ∀ j, (G.gate j).simple) (hp : G.protectedOR) (ha : G.legal a) :
    Nonempty (Motion (B.dock D)) ↔
      Relation.ReflTransGen (Flip G.legal) a (fun _ => true) := by
  constructor
  · rintro ⟨M⟩
    exact B.front_necessary D (restrictFront M) (B.apart D hs ha M) hs ha

  · intro run
    obtain ⟨M,_⟩ := (B.rooted_iff D hs hp ha).mpr run
    exact ⟨M⟩

end Fitted
#print axioms FreeNet.Fitted.closed_iff
#print axioms FreeNet.Fitted.weak_iff
end FreeNet
