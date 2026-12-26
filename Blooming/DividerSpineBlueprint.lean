import DividerSpineFaces
import DividerSpinePath

noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleShell SaddleShell.DividerMotion Build
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512
variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ}
namespace Scheme
variable (Z : Scheme I) (S : Scale I r D)

structure Joints where
  get : Tile I → Joint
  frame : ∀ i, (get i).frame = (Z.frame S i).basis

namespace Joints
variable {Z S} (A : Z.Joints S) {i j : Tile I}

def plate (i : Tile I) := (Z.transport A.get i).place (Z.planar S i)

variable (Z S) in
def parentEdge (h : Z.link i j) := (Z.matched S (Front.finish Z S) h).1.choose
variable (Z S) in
def childEdge (h : Z.link i j) := (Z.matched S (Front.finish Z S) h).2.choose

variable (Z S) in
theorem flat_equal (h : Z.link i j) :
    (Z.planar S i).foot (parentEdge Z S h) = (Z.planar S j).foot (childEdge Z S h) :=
  (Z.matched S (Front.finish Z S) h).1.choose_spec.trans
    (Z.matched S (Front.finish Z S) h).2.choose_spec.symm

theorem signs (h : Z.link i j) :
    (Z.planar S i).Support (parentEdge Z S h) (A.get j).frame ∧
    (Z.planar S j).Support (childEdge Z S h) (Motion.oppose ∘ (A.get j).frame) := by
  rw [A.frame]
  exact Z.flat_supports S h (flat_equal Z S h)

def pair (h : Z.link i j) : (A.plate i).Pair (A.plate j) (Z.ready A.get j) :=
  Original.Pair.of_foot _ _ _ (parentEdge Z S h) (childEdge Z S h)
    (by
      rw [Z.ready_edge A.get h]
      exact (Z.transport A.get i).left (A.signs h).1)
    (by
      rw [Z.ready_edge A.get h]
      exact Motion.right _ _ (A.signs h).2 (Z.transport_edge A.get h))
    (Motion.match_foot _ _ (A.signs h).1 (flat_equal Z S h) (Z.transport_edge A.get h))

variable (Z S) in
theorem parentTag (h : Z.link i j) :
    Z.tag S (Front.finish Z S) i (parentEdge Z S h) = some j ∧
    ∀ b, Z.tag S (Front.finish Z S) i ((Z.planar S i).angle (parentEdge Z S h) b) = none := by
  have ht : Z.target i j = j := ite_eq_left h
  have e : Z.hit S (Front.finish Z S) i (parentEdge Z S h) j :=
    ⟨.inl h,by rw [ht]; exact (Z.matched S (Front.finish Z S) h).1.choose_spec⟩
  exact ⟨(Z.tags (Front.stop_stage Z S) e).1.trans (congrArg some ht),
    (Z.tags (Front.stop_stage Z S) e).2⟩

variable (Z S) in
theorem childTag (h : Z.link i j) :
    Z.tag S (Front.finish Z S) j (childEdge Z S h) = some j ∧
    ∀ b, Z.tag S (Front.finish Z S) j ((Z.planar S j).angle (childEdge Z S h) b) = none := by
  have ht : Z.target j i = j := ite_eq_right (Z.link_asymm h)
  have e : Z.hit S (Front.finish Z S) j (childEdge Z S h) i :=
    ⟨.inr h,by rw [ht]; exact (Z.matched S (Front.finish Z S) h).2.choose_spec⟩
  exact ⟨(Z.tags (Front.stop_stage Z S) e).1.trans (congrArg some ht),
    (Z.tags (Front.stop_stage Z S) e).2⟩

def build : Blueprint (Tile I) where
  panel := A.plate
  hub := root I
  spare := Z.spare S
  edge := Z.link
  parent := Z.predecessor
  unique := fun _ _ _ => Z.link_unique
  joint := Z.ready A.get
  path := Z.list A.get
  root := Z.walk_root _ _
  path_eq := fun _ _ => Z.list_edge A.get
  pair := fun _ _ => A.pair
  hinge := Z.tag S (Front.finish Z S)
  pHinge := fun _ _ h => (parentTag Z S h).1
  cHinge := fun _ _ h => (childTag Z S h).1
  pFree := fun _ _ h b => (parentTag Z S h).2 b
  cFree := fun _ _ h b => (childTag Z S h).2 _
  bridge := Z.bridge_tag (Front.stop_stage Z S)

theorem count (i : Tile I) :
    (A.build.panel i).polygon.verts.card ≤ 12 := Z.twelve_sides S (Front.finish Z S) i

theorem hub (P : Point) :
    S.dock.basis ((A.build.panel A.build.hub).frame.f P) =
      bridgeCoordinates ((A.build.panel A.build.hub).side A.build.spare) P := by
  change S.dock.basis ((Z.transport A.get (root I)).f ((Z.base S none).frame.f P)) =
    bridgeCoordinates ((Z.base S none).side (Z.spare S)) P
  rw [transport,Z.walk_root]
  exact Z.docking S P

#print axioms build
#print axioms hub
end Joints
end Scheme
end FreeNet.Distributed.Twelve
