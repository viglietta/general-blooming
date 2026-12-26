import RadialFrame

noncomputable section
namespace FreeNet
open SaddleKin Real SaddleShell Set
variable {E V : Type} [Fintype E] [Fintype V]
variable {G : Network E V} {j₀ : V} {a : E → Bool}
variable {H : Ports (Pin E V)} {μ : ℝ} {F : Family H μ} {C : Cuts F}

abbrev Run (C : Cuts F) := ∀ {m}, C.Mark m → ℝ → Point

def labelAt (a : E → Bool) (G : Network E V) {i : Pin E V} (p : C.Mark (some i))
    (y z : ℝ) : Prop :=
  p.on .front ∧ (F.panel (some i)).physical p.pos =
    coords (moved ((rig E V).angles (G.start a)) i y z)

theorem Fitted.has_label (B : Fitted G j₀ a C) {i : Pin E V} {y z : ℝ}
    (h : (y,z) ∈ onLeaf G j₀ i) : ∃ p : C.Mark (some i), labelAt a G p y z := by
  have hp : coords (moved ((rig E V).angles (G.start a)) i y z) ∈ (F.panel (some i)).front := by
    rw [B.fronts]
    exact ⟨(y,z),h,rfl⟩
  obtain ⟨q,⟨hq,h0⟩,eq⟩ := hp
  exact ⟨⟨q,none,⟨hq,Or.inl h0⟩,Or.inl ⟨hq,Or.inl h0⟩⟩,⟨rfl,h0⟩,eq⟩

structure Planes (B : Fitted G j₀ a C) (move : Run C) where
  pose : Pin E V → ℝ → ℝ → ℝ → Point
  rigid : ∀ i t, t ∈ Icc (0:ℝ) 4 → planeMove (pose i t)
  cont : ∀ i r z, Continuous (fun t => pose i t r z)
  start : ∀ i, pose i 0 = radial (F.φ i)
  finish : ∀ i, pose i 4 = radial π
  realizes : ∀ i (p : C.Mark (some i)), p.on .front → ∀ r z,
    (axisFrame i).basis ((F.panel (some i)).physical p.pos) = radial (F.φ i) r z →
    ∀ t ∈ Icc (0:ℝ) 4, (axisFrame i).basis (move p t) = pose i t r z

def Apart (G : Network E V) (j₀ : V) (a : E → Bool) (C : Cuts F) (move : Run C) :=
  ∀ i j, i ≠ j → ∀ (p : C.Mark (some i)) (q : C.Mark (some j)) y z u w,
  labelAt a G p y z → labelAt a G q u w → (y,z) ∈ interior (onLeaf G j₀ i) →
  (u,w) ∈ interior (onLeaf G j₀ j) → ∀ t ∈ Icc (0:ℝ) 4, move p t ≠ move q t

namespace Planes
variable {B : Fitted G j₀ a C} {move : Run C} (P : Planes B move)

def readAt (t : ℝ) : Angles E V := fun i =>
  extract ((rig E V).dir i) (baseAngle i) (P.pose i t 1 0)

theorem cont_read : Continuous P.readAt :=
  continuous_pi fun i => (extract_cont _ _).comp (P.cont i 1 0)

theorem read_start : P.readAt 0 = (rig E V).angles (G.start a) := by
  rw [← start_angles]
  funext i
  rw [readAt,P.start,B.phase,read_radial]

theorem read_finish : P.readAt 4 = asSpin flat := by
  funext i
  have r := read_radial (flat (E := E) (V := V)) i
  rw [end_incl] at r
  rw [readAt,P.finish]
  exact r

theorem read_point {i : Pin E V} {p : C.Mark (some i)} {y z t : ℝ}
    (h : labelAt a G p y z) (hp : (y,z) ∈ onLeaf G j₀ i) (ht : t ∈ Icc (0:ℝ) 4) :
    coords (moved (P.readAt t) i y z) = move p t := by
  obtain ⟨r,v,hr,hv⟩ := initial_radial B i y z hp
  rw [← h.2] at hv
  apply (axisFrame i).basis.injective
  rw [whole_frame,hr,P.realizes i p h.1 r v hv t ht]
  exact ((P.rigid i t ht).extracted (axis_pos i) (baseAngle i)).2 r v

include P in
theorem necessary (hs : ∀ j, (G.gate j).simple) (ha : G.legal a)
    (no : Apart G j₀ a C move) :
    Relation.ReflTransGen (Flip G.legal) a (fun _ => true) := by
  apply (rig E V).flat_necessary G j₀ ha hs (flat_support (V := V) .s)
  apply JoinedIn.ofLine (f := fun t => P.readAt (4*t))
  · exact (P.cont_read.comp (continuous_const.mul continuous_id)).continuousOn
  · simp [P.read_start]
  · simp [P.read_finish]
  rintro _ ⟨t,ht,rfl⟩
  have hu : 4*t ∈ Icc (0:ℝ) 4 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  refine ⟨fun i => ((P.rigid i _ hu).extracted (axis_pos i) (baseAngle i)).1,?_⟩
  intro l k y z u w hl hk he
  have a₁ := inL G j₀ l hl
  have a₂ := inR G j₀ k hk
  obtain ⟨p,hp⟩ := B.has_label (interior_subset a₁)
  obtain ⟨q,hq⟩ := B.has_label (interior_subset a₂)
  apply no _ _ (by simp) p q _ _ _ _ hp hq a₁ a₂ _ hu
  refine (P.read_point hp (interior_subset a₁) hu).symm.trans
    (Eq.trans ?_ (P.read_point hq (interior_subset a₂) hu))
  exact congrArg coords he

end Planes
#print axioms FreeNet.Planes.necessary
end FreeNet
