import DividerSpineTags

noncomputable section
namespace FreeNet.Distributed.Twelve.Build
open SaddleShell SaddleShell.DividerMotion Real
open scoped Classical
set_option maxHeartbeats 750000

structure Motion where
  f : Point ≃ₜ Point
  rigid : ∀ P Q, sqDist (f P) (f Q) = sqDist P Q

namespace Motion
variable (M N : Motion)

def blank : Motion := ⟨Homeomorph.refl _,fun _ _ => rfl⟩

def comp : Motion := ⟨N.f.trans M.f,fun p q => (M.rigid _ _).trans (N.rigid p q)⟩

def tilt (a : ℝ) : Point ≃ₜ Point where
  toFun := turn 0 0 a
  invFun := turn 0 0 (-a)
  left_inv p := by rw [SaddleKin.Frame.compose,add_neg_cancel,turn_zero]
  right_inv p := by rw [SaddleKin.Frame.compose,neg_add_cancel,turn_zero]
  continuous_toFun := by unfold turn; fun_prop
  continuous_invFun := by unfold turn; fun_prop

def pose (J : Joint) (u : ℝ) : Motion where
  f := (J.frame.trans (tilt (J.angle u - π))).trans J.frame.symm
  rigid p q := by
    change sqDist (J.frame.symm (turn 0 0 (J.angle u-π) (J.frame p)))
      (J.frame.symm (turn 0 0 (J.angle u-π) (J.frame q))) = _
    rw [← J.rigid,J.frame.apply_symm_apply,J.frame.apply_symm_apply,turn_rigid,J.rigid]

theorem pose_read (J : Joint) (u : ℝ) (P : Point) :
    (pose J u).f P = J.frame.symm (turn 0 0 (J.angle u-π) (J.frame P)) := rfl

theorem pose_start (J : Joint) (P : Point) :
    (pose J 0).f P = J.frame.symm (turn 0 0 (J.start-π) (J.frame P)) := by
  rw [pose_read,J.zero]

def adjust (J : Joint) : Joint where
  frame := M.f.symm.trans J.frame
  rigid P Q := by
    change sqDist (J.frame (M.f.symm P)) (J.frame (M.f.symm Q)) = _
    rw [J.rigid,← M.rigid,M.f.apply_symm_apply,M.f.apply_symm_apply]
  start := J.start
  initial := J.initial
  angle := J.angle
  cont := J.cont
  zero := J.zero
  finish := J.finish

theorem adjust_rotate (J : Joint) (P : Point) (u : ℝ) :
    (M.adjust J).rotate 0 false u (M.f ((pose J 0).f P)) = M.f ((pose J u).f P) := by
  change M.f (J.frame.symm (turn 0 0 (J.angle u-J.start)
    (J.frame (M.f.symm (M.f ((pose J 0).f P)))))) = _
  rw [M.f.symm_apply_apply,pose_start,J.frame.apply_symm_apply,SaddleKin.Frame.compose,
      show J.start-π+(J.angle u-J.start) = J.angle u-π by ring,pose_read]

def place (A : Original) : Original :=
  { A with frame := Placement.ofRigid (M.f ∘ A.frame.f) (M.f.continuous.comp A.frame.cont) (fun _ _ => (M.rigid _ _).trans (A.frame.rigid _ _)) }

theorem front (A : Original) (P : Point) :
    P ∈ (M.place A).front ↔ ∃ X ∈ A.front, M.f X = P := by
  constructor
  · rintro ⟨z,hz,rfl⟩; exact ⟨_,⟨z,hz,rfl⟩,rfl⟩
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩; exact ⟨z,hz,rfl⟩

theorem foot (A : Original) (i : A.Edge) :
    (M.place A).foot i = M.f '' A.foot i := by
  ext X
  constructor
  · rintro ⟨z,hz,e,rfl⟩; exact ⟨_,⟨z,hz,e,rfl⟩,rfl⟩
  · rintro ⟨_,⟨z,hz,e,rfl⟩,rfl⟩; exact ⟨z,hz,e,rfl⟩

def oppose (P : Point) : Point := (-P.1,P.2.1,P.2.2)

theorem reflected (J : Joint) (P : Point) :
    Placement.reflected J.start (J.frame ((pose J 0).f P)) = oppose (J.frame P) := by
  rw [pose_start,J.frame.apply_symm_apply]
  simp only [Placement.reflected,inLeaf,turn,oppose,cos_sub,sin_sub,cos_pi,sin_pi,Prod.mk.injEq]
  refine ⟨?_,?_,trivial⟩
  · linear_combination -(J.frame P).1 * sin_sq_add_cos_sq J.start
  · linear_combination (J.frame P).2.1 * sin_sq_add_cos_sq J.start

theorem fixed (J : Joint) {P : Point} (hx : (J.frame P).1 = 0)
    (hy : (J.frame P).2.1 = 0) : (pose J 0).f P = P := by
  apply J.frame.injective
  rw [pose_start,J.frame.apply_symm_apply]
  ext <;> simp [turn,hx,hy]

variable {A B : Original} {J : Joint} {i : A.Edge} {j : B.Edge}

theorem match_foot (ha : A.Support i J.frame)
    (he : A.foot i = B.foot j) (hn : N = M.comp (pose J 0)) :
    (M.place A).foot i = (N.place B).foot j := by
  rw [M.foot,N.foot,← he,hn]
  apply Set.image_congr
  intro P hp
  have e : (J.frame P).2.1 = 0 := by
    obtain ⟨z,hz,rfl⟩ := Matched.contains A i hp
    exact ha.height _
  change M.f P = M.f ((pose J 0).f P)
  rw [fixed J (ha.zero _ hp) e]

theorem left (ha : A.Support i J.frame) :
    (M.place A).Support i (M.adjust J).frame := by
  have e (P : Point) : (M.adjust J).frame (M.f P) = J.frame P :=
    congrArg J.frame (M.f.symm_apply_apply _)
  constructor
  · intro P; exact (congrArg (fun v : Point => v.2.1) (e (A.frame.f P))).trans (ha.height P)
  · intro X hx
    rw [M.foot] at hx
    obtain ⟨x,hx,rfl⟩ := hx
    rw [e]
    exact ha.zero _ hx
  · intro X hx
    obtain ⟨x,hx',rfl⟩ := (M.front _ _).mp hx
    rw [e]
    exact ha.positive _ hx'

theorem right (hb : B.Support j (oppose ∘ J.frame)) (hn : N = M.comp (pose J 0)) :
    (N.place B).Support j (Placement.reflected (M.adjust J).start ∘ (M.adjust J).frame) := by
  let g := Placement.reflected (M.adjust J).start ∘ (M.adjust J).frame
  have e (P : Point) : g (N.f P) = oppose (J.frame P) := by
    rw [hn]
    change Placement.reflected J.start (J.frame (M.f.symm (M.f ((pose J 0).f P)))) = _
    rw [M.f.symm_apply_apply,reflected]
  constructor
  · intro P; exact (congrArg (fun v : Point => v.2.1) (e (B.frame.f P))).trans (hb.height P)
  · intro X hx
    rw [N.foot] at hx
    obtain ⟨x,hx,rfl⟩ := hx
    change (g _).1 = _
    rw [e]
    exact hb.zero _ hx
  · intro X hx
    obtain ⟨x,hx',rfl⟩ := (N.front _ _).mp hx
    change _ ≤ (g _).1
    rw [e]
    exact hb.positive _ hx'

#print axioms right
#print axioms adjust_rotate
end Motion
end FreeNet.Distributed.Twelve.Build
