import Uniform

namespace FreeNet
noncomputable section
open SaddleKin
variable {E V : Type} [Fintype E] [Fintype V]

def front (G : Network E V) (j₀ : V) (b : Angles E V) (i : Pin E V) :
    Set SaddleShell.Point :=
  (fun p => coords (moved b i p.1 p.2)) '' onLeaf G j₀ i

def spaced (G : Network E V) (j₀ : V) : Set (Angles E V) := {b |
  b ∈ safeDisk G j₀ ∧ ∀ i j, i ≠ j → ∀ P ∈ front G j₀ b i, ∀ Q ∈ front G j₀ b j,
    ((rho E V)^47)^2 ≤ SaddleShell.sqDist P Q}

theorem too_close {a b : SaddleKin.V} {r : ℝ} (hr : 0 < r)
    (h : SaddleShell.sqDist (coords a) (coords b) < (r^47)^2) : close r a b := by
  have pos := pow_pos hr 47
  simp only [SaddleShell.sqDist,coords] at h
  have x := sq_nonneg (a.x-b.x)
  have y := sq_nonneg (a.y-b.y)
  have z := sq_nonneg (a.z-b.z)
  unfold close
  refine ⟨?_,?_,?_⟩ <;> rw [abs_le] <;> constructor <;> nlinarith

theorem OrderOK.spaced {x : Pin E V → ℝ} (h : OrderOK x)
    {G : Network E V} {j₀ : V} (safe : asSpin x ∈ safeDisk G j₀)
    (opp : opposite G j₀ (asSpin x)) : asSpin x ∈ FreeNet.spaced G j₀ := by
  refine ⟨safe, ?_⟩
  rintro i j ne _ ⟨⟨y,z⟩,hi,rfl⟩ _ ⟨⟨u,w⟩,hj,rfl⟩
  by_contra! bad
  have c := too_close (tiny E V).pos bad
  by_cases he : side i = side j
  · rcases lt_or_gt_of_ne (fun eq => ne (same_ix he eq) : ix j ≠ ix i) with lt | gt
    · exact h.far hi hj he lt c
    · exact h.far hj hi he.symm gt c.symm
  · rcases i with l|k <;> rcases j with m|n
    · exact he rfl
    · exact opp l n y z u w hi hj c
    · exact opp m k u w y z hj hi c.symm
    · exact he rfl

theorem chart_spaced (G : Network E V) (j₀ : V) (hs : ∀ j, (G.gate j).simple)
    {a : State E V} (h : a ∈ G.clear j₀) : (rig E V).angles a ∈ spaced G j₀ := by
  rw [← start_angles]
  apply (chart_order a (signal_all h.1.1 h.1.2.1 h.1.2.2)).spaced
  · rw [start_angles]
    exact chart_safe G j₀ hs h
  rw [start_angles]
  intro l k y z u w hl hr bad
  simp only [moved] at bad
  rw [(rig E V).placeL G j₀ a l k, (rig E V).placeR G j₀ a l k] at bad
  exact SaddleMount.plate_strong (rig E V) G j₀ hs h l k y z u w hl hr
    ⟨bad.1,bad.2.1,bad.2.2⟩

theorem sweep_spaced (G : Network E V) (j₀ : V) :
    JoinedIn (spaced G j₀) ((rig E V).angles Network.released) (asSpin flat) :=
  sweep_join _ (fun t => (sweep_order t).spaced
    ((sweep_order t).safe (sweep_cross G j₀ t)) (final_gap G j₀ t))

theorem uniform_iff (G : Network E V) (j₀ : V) (hs : ∀ j, (G.gate j).simple)
    (hp : G.protectedOR) {a : E → Bool} (ha : G.legal a) :
    JoinedIn (spaced G j₀) ((rig E V).angles (G.start a)) (asSpin flat) ↔
      Relation.ReflTransGen (Flip G.legal) a (fun _ => true) := by
  constructor
  · exact fun p => (all_plates G j₀ hs hp ha).mp (p.mono fun _ h => h.1)
  · intro h
    refine JoinedIn.trans ?_ (sweep_spaced G j₀)
    apply ((G.enough j₀ hp ha h).map (rig E V).angles_cont.continuousOn).mono
    rintro _ ⟨z,hz,rfl⟩
    exact chart_spaced G j₀ hs hz

theorem endpoints (G : Network E V) (j₀ : V) (hs : ∀ j, (G.gate j).simple)
    {a : E → Bool} (ha : G.legal a) :
    (rig E V).angles (G.start a) ∈ spaced G j₀ ∧ asSpin flat ∈ spaced G j₀ :=
  ⟨chart_spaced G j₀ hs (G.core_clear j₀ (G.ready_core (G.initial ha))),
    (sweep_spaced G j₀).target_mem⟩

#print axioms FreeNet.uniform_iff
#print axioms FreeNet.endpoints
end
end FreeNet
