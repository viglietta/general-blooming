import DividerSpineShell
import DividerSite

noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleShell SaddleShell.DividerMotion Real
open scoped Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r D μ η δ : ℝ}
    {Z : Scheme I} {S : Scale I r D}

theorem Scheme.moving_end (Z : Scheme I) (J : Tile I → Joint) (i : Tile I) (X : Point) :
    Z.moving J 1 i X = X := by
  by_cases h : i = root I
  · subst i; exact Z.moving_root _ _ _
  obtain ⟨j,e⟩ := Z.predecessor i h
  rw [Z.moving_edge J e,Z.moving_end J j,Build.Motion.pose_read,(J i).finish,
    sub_self,turn_zero,Homeomorph.symm_apply_apply]
termination_by Z.grade i
decreasing_by exact (Z.rank e).le

theorem plate_front (A : Plate μ η) :
    (Plate.Face.front (A:=A)).polygon = A.front := by
  ext P
  constructor
  · rintro ⟨⟨x,y,z⟩,⟨hc,hz⟩,rfl⟩
    change z = 0 at hz
    subst z
    refine ⟨x,y,hc,?_⟩
    simp [Plate.physical,SaddleShell.placed]
  · rintro ⟨x,y,hc,rfl⟩
    refine ⟨⟨x,y,0⟩,⟨hc,rfl⟩,?_⟩
    simp [Plate.physical,SaddleShell.placed]

namespace Scheme.Joints
variable (A : Z.Joints S) (g : A.build.Good μ η δ)
  (X : DividerTree.Slabs.Actual Z.D.mount g.tree)

theorem base_eq (i : Tile I) :
    X.polygon (X.layout.base false i) = (A.build.panel i).front := by
  rw [X.polygon_base]
  exact (plate_front (g.plate i)).trans (g.front i)

theorem net_front (i : Tile I) (P : Point) (h : P ∈ (A.build.panel i).front) :
    X.net (X.layout.base false i) P = DividerMotion.run 0 false 1 (A.build.path i) P := by
  rw [← g.front,← plate_front] at h
  obtain ⟨p,hp,rfl⟩ := (Plate.Face.front (A:=g.tree.plate i)).mem.mp h
  change X.net (X.name i .front) _ = _
  refine (X.read_net (i:=i) (p:=p) hp).trans ?_
  rw [Tree.Bridge.net,Tree.Bridge.releaseAt,
    Dock.fixed ((X.dock.height p).trans (Plate.Mark.front_height hp)),Tree.Bridge.coord,
    Homeomorph.symm_apply_apply,Tree.carry,p.stationary (.inl hp.1) 0]
  have hrear : p.rear = false := by
    simp [Plate.Mark.rear,Plate.Mark.front_height hp,(g.tree.plate i).thick.ne]
  rw [hrear,Blueprint.run_front]
  rfl

theorem net_site (i : Tile I) {x : SaddlePolygon.Point} (h : x ∈ Z.zone S i) :
    X.net (X.layout.base false i) (Hinge.site A i x) = Z.spatial S (Front.finish Z S) i x := by
  rw [A.net_front g X i _ (Hinge.site_mem A h)]
  exact Z.moving_end A.get i _

#print axioms net_site
end Scheme.Joints
end FreeNet.Distributed.Twelve
