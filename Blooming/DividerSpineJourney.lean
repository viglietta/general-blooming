import DividerSpineBlueprint
import DividerPoseSafeAction
import DividerMotionRealize

noncomputable section
namespace FreeNet.Distributed.Twelve.Scheme
open SaddleKin (coords)
open SaddleShell SaddleShell.DividerMotion Build
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ} {Z : Scheme I} {S : Scale I r D}

namespace Joints
variable (A : Z.Joints S) {u σ η : ℝ} {q : Blade I → ℝ}

def At (u σ : ℝ) (q : Blade I → ℝ) := ∀ j, (A.get j).angle u = Z.angle S σ q j

theorem action_eq (h : A.At u σ q) (i : Tile I) (P : Point) :
    (Motion.pose (A.get i) u).f P = Z.action S σ q i P := by
  rw [Motion.pose_read,h i,A.frame]
  rfl

theorem moving_support (h : A.At u σ q) (p : DividerTree.Support (groups I)) (P : Point) :
    Z.moving A.get u (.inl p) P =
      coords (Z.follow S (bent I σ) p (SaddleKin.point P)) := by
  cases p with
  | none => exact Z.moving_root _ _ _
  | some g =>
    obtain ⟨s,i⟩ := g
    let w := DividerSpine.before s i
    have e : Z.link (.inl w) (.inl (some (s,i))) := ⟨s,i,rfl,rfl⟩
    rw [Z.moving_edge A.get e,A.action_eq h,Z.follow_support S σ q]
    exact moving_support h w _
termination_by DividerTree.supportDepth p
decreasing_by exact (Z.rank e).le

theorem moving_zone (h : A.At u σ q) (i : Tile I) (x : SaddlePolygon.Point) :
    Z.moving A.get u i (Z.spatial S (Front.finish Z S) i x) =
      Z.shifted S (bent I σ) q i x := by
  rcases i with p|b
  · change Z.moving A.get u (.inl p) (coords (S.leftChain.onto r x)) =
      coords (Z.follow S (bent I σ) p (S.leftChain.onto r x))
    exact A.moving_support h p (coords (S.leftChain.onto r x))
  · have e : Z.link (.inl (Z.D.mount b)) (.inr b) := rfl
    rw [Z.moving_edge A.get e,A.action_eq h,Z.follow_edge S σ q e]
    exact A.moving_support h _ _

theorem start_front (i : Tile I) (X : Point) :
    X ∈ (A.build.panel i).front ↔ ∃ z ∈ Z.zone S i,
      (Z.transport A.get i).f (Z.spatial S (Front.finish Z S) i z) = X := by
  change X ∈ ((Z.transport A.get i).place (Z.planar S i)).front ↔ _
  rw [Motion.front]
  constructor
  · rintro ⟨Y,hY,rfl⟩
    obtain ⟨z,hz,rfl⟩ := (Z.front_iff S (Front.finish Z S) i _).mp hY
    exact ⟨z,hz,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_,(Z.front_iff S (Front.finish Z S) i _).mpr ⟨z,hz,rfl⟩,rfl⟩

theorem actual (h : A.At u σ q) (i : Tile I) (X : Point)
    (hx : X ∈ (A.build.panel i).front) :
    ∃ x ∈ Z.zone S i, DividerMotion.run 0 false u (A.build.path i) X =
      Z.shifted S (bent I σ) q i x := by
  obtain ⟨x,hy,rfl⟩ := (A.start_front i X).mp hx
  exact ⟨x,hy,A.moving_zone h i x⟩

theorem bridge_foot :
    (A.build.panel A.build.hub).foot A.build.spare = (Z.base S none).foot (Z.spare S) := by
  change ((Z.transport A.get (root I)).place (Z.base S none)).foot (Z.spare S) = _
  rw [transport,Z.walk_root,Motion.foot]
  exact Set.image_id _

theorem safe (h : A.At u σ q) (g : Z.Gap S η (bent I σ) q)
    (a : ∀ i, Active (A.get i).start ((A.get i).angle u))
    (s : ∀ i j, Z.link i j → Shallow (Z.list A.get i) u) :
    A.build.Safe η u := by
  constructor
  · exact fun _ j _ => a j
  · exact s
  · intro i j ne ei ej P hp Q hq
    obtain ⟨x,hx,e⟩ := A.actual h i P hp
    obtain ⟨y,hy,f⟩ := A.actual h j Q hq
    rw [e,f]
    exact g.apart i j ne ei ej x hx y hy
  · intro i ne P hp Q hq
    obtain ⟨y,hy,f⟩ := A.actual h i Q hq
    rw [A.bridge_foot] at hp
    rw [f]
    exact g.foot i ne P hp y hy

def landing (h : A.At 1 σ q) (g : Z.Gap S η (bent I σ) q) : A.build.Landing η where
  frame := S.dock.basis
  rigid := S.dock.rigid
  root := A.hub
  far := by
    intro i ne P hp
    obtain ⟨x,hx,e⟩ := A.actual h i P hp
    rw [e]
    exact g.dock i ne x hx

#print axioms safe
#print axioms landing
end Joints
end FreeNet.Distributed.Twelve.Scheme
