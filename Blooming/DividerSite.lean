import DividerWeld
import DividerSpineJourney

noncomputable section
namespace FreeNet.Distributed.Twelve.Hinge
open SaddleKin SaddleMount SaddleMount.DividerPose DividerTree DividerSpine
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ}
  (Z : Scheme I) (S : Scale I r D)

open SaddleShell SaddleShell.DividerMotion Scheme
variable {U : Type} [TopologicalSpace U] {Z S} (A : Z.Joints S) {σ : ℝ}

def site (i : Tile I) (z : SaddlePolygon.Point) :=
  (Z.transport A.get i).f (Z.spatial S (Front.finish Z S) i z)

def frameAt (a : Angles I) : Tile I → Carrier := Sum.elim (plateAt Z S a) (leafAt Z S a)

theorem pinned_act (L : Axis) (x : ℝ) (b : Spin) : L.act b (L.line x) = L.line x := by
  apply L.frame.basis.injective
  rw [L.acts,L.on_axis]
  simp [circleMap]

theorem carried (a : Angles I) (p : Support (groups I)) (x : Point) :
    (plateAt Z S a p).f x = coords (Z.follow S a p (point x)) := by
  have e := ref Z S a p (point x)
  rcases p with _|⟨_|_,j⟩ <;> exact e

theorem linked (a : Angles I) {i j : Tile I} (e : Z.link i j) (x : ℝ) :
    (frameAt (Z:=Z) (S:=S) a j).f ((axle Z S j).line x) =
    (frameAt (Z:=Z) (S:=S) a i).f ((axle Z S j).line x) := by
  rcases i with p|p <;> rcases j with z|b
  · obtain ⟨s,k,rfl,rfl⟩ := e
    let L := pivot Z S s k
    change (plateAt Z S a (some (s,k))).f (L.line x) = (plateAt Z S a (before s k)).f (L.line x)
    have q := pinned_act L x (asSpin a s k)
    rw [Axis.line,ref,assemble,← ref]
    exact congrArg (plateAt Z S a (before s k)).f q
  · change p = Z.D.mount b at e
    subst p
    change (leafAt Z S a b).f ((spindle Z S b).line x) = _
    simp only [frameAt,Sum.elim_inl,leafAt,Carrier.thenDo,Homeomorph.trans_apply,
      Carrier.turn_applies,pinned_act,axle]
  · exact False.elim e
  · exact False.elim e

variable (h0 : A.At 0 σ (Front.dial r (home I)))

theorem site_mem {i : Tile I} {x} (h : x ∈ Z.zone S i) : site A i x ∈ (A.build.panel i).front :=
  (A.start_front _ _).mpr ⟨x,h,rfl⟩

include h0
theorem startSupport (p : Support (groups I)) (P : Point) :
    (Z.transport A.get (.inl p)).f P = (plateAt Z S (bent I σ) p).f P := by
  have g := A.moving_support h0 p P
  rw [moving,run_zero] at g
  exact g.trans (carried _ _ _).symm

theorem startBlade (b : Blade I) (z : SaddlePolygon.Point) :
    site A (.inr b) z = (leafAt Z S (bent I σ) b).f (coords (material Z S b z)) := by
  have g := A.moving_zone h0 (.inr b) z
  rw [moving,run_zero,Z.shifted_blade,Front.spin_dial] at g
  exact g.trans (ref_leaf _ _ _ _ _).symm

theorem shared {i j : Tile I} (e : Z.link i j) {x : ℝ} (hx : (axle Z S j).line x ∈ Z.weld S j) :
    let Y := (frameAt (Z:=Z) (S:=S) (bent I σ) i).f ((axle Z S j).line x)
    Y ∈ (A.build.panel i).front ∧ Y ∈ (A.build.panel j).front := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := Z.matched S (Front.finish Z S) e
  have u := Matched.contains _ a (ha.symm ▸ hx)
  have v := Matched.contains _ b (hb.symm ▸ hx)
  have x0 := le_antisymm (Z.child_sign S e v) (Z.parent_sign S e u)
  have y0 : ((Z.frame S j).basis ((axle Z S j).line x)).2.1 = 0 := by
    rw [Z.section_height]
    obtain ⟨z,_,eq⟩ := u
    rw [← eq,Z.planar_height]
  let P := (axle Z S j).line x
  have t : (Z.transport A.get i).f P =
      (frameAt (Z:=Z) (S:=S) (bent I σ) i).f P := by
    cases i with
    | inl p => exact startSupport A h0 p P
    | inr p => exact False.elim e
  have eq : (Z.transport A.get j).f P = (Z.transport A.get i).f P := by
    rw [Z.transport_edge _ e]
    simp only [Build.Motion.comp,Homeomorph.trans_apply]
    apply congrArg (Z.transport A.get i).f
    apply Build.Motion.fixed
    · rw [A.frame]; exact x0
    · rw [A.frame]; exact y0
  dsimp only
  rw [← t]
  constructor
  · obtain ⟨z,hz,m⟩ := (Z.front_iff S _ i _).mp u
    exact (A.start_front i _).mpr ⟨_,hz,congrArg (Z.transport A.get i).f m⟩
  · obtain ⟨z,hz,m⟩ := (Z.front_iff S _ j _).mp v
    exact (A.start_front j _).mpr ⟨_,hz,(congrArg (Z.transport A.get j).f m).trans eq⟩

#print axioms shared
end FreeNet.Distributed.Twelve.Hinge
