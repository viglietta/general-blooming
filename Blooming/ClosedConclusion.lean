import FaceMotion
import ShellProgram

noncomputable section
namespace FreeNet.Program
open SaddleShell Set Source.Marked Complexity Bridge

variable {n : ℕ} {I : SingleCut.Instance n}

namespace Build
variable (Z : Build I)

theorem bloom_iff (r : ContactPolicy) : Nonempty (Bloom Z.W r) ↔ I.canReverse :=
  (Z.fit.bloom_iff Z.attachment (gates I) (protected_or_net I) (initial I) r).trans
    (reach_iff I)

theorem invariant (Y : Build I) (r s : ContactPolicy) :
    Nonempty (Bloom Z.W r) ↔ Nonempty (Bloom Y.W s) :=
  (Z.bloom_iff r).trans (Y.bloom_iff s).symm

theorem exact_motion (r : ContactPolicy) (h : Nonempty (Bloom Z.W r)) :
    ∃ M : Motion Z.W, ∀ u ∈ Ioc (0:ℝ) 4, ∀ m k (p : Z.C.Mark m) (q : Z.C.Mark k)
      (d : Cuts.Label Z.F m) (e : Cuts.Label Z.F k), p.on d → q.on e →
      (M.move p u = M.move q u ↔ p.home = q.home ∧ Z.C.SameCopy p.home ⟨m,d⟩ ⟨k,e⟩) := by
  obtain ⟨M⟩ := Z.yes.mpr ((Z.bloom_iff r).mp h)
  exact ⟨M,fun _ hu _ _ _ _ _ _ hp hq => M.exact_contact hu hp hq⟩

structure ClosedGeometry : Prop where
  ball :
    ∃ b : Metric.closedBall center3 (1/2) ≃ₜ Z.F.solid,
    ∃ s : Metric.sphere center3 (1/2) ≃ₜ Z.F.skin,
      ∀ P, (s P : Point) = (b ⟨P.1,Metric.sphere_subset_closedBall P.2⟩ : Point)
  strict : StrictDrawing Z.C Z.W.draw
  faces : ∀ d, Convex ℝ (Z.C.polygon d) ∧ PlanarFace (Z.C.polygon d) ∧
      HasTriangle (Z.C.polygon d) ∧ ∃ V : Set Point, V.Finite ∧
        Z.C.polygon d = convexHull ℝ V ∧ ∀ P ∈ V, IsCorner (Z.C.polygon d) P
  valence : ∀ P, {d | Z.C.Lies P d}.Finite ∧ {d | Z.C.Lies P d}.ncard ≤ 4
  genuine : ∀ d e, d ≠ e → (Z.C.Joint d e).Nonempty →
    ¬ PlanarFace (Z.C.polygon d ∪ Z.C.polygon e)
  retained : ∀ d e, Z.C.Adjacent d e → Cuts.Segment (Z.C.Joint d e) ∧
    ¬ PlanarFace (Z.C.polygon d ∪ Z.C.polygon e)

theorem geometry : Z.ClosedGeometry where
  ball := Z.ball
  strict := Z.strict
  faces d := ⟨Z.C.polygon_convex d,Z.C.sharp_polygon d⟩
  valence := Z.C.degree_four
  genuine _ _ := Z.C.noncoplanar
  retained _ _ := Z.C.folded_hinge

end Build

def geometricTable (r : ContactPolicy) : Language :=
  Source.Wire.recorded (fun i => ∃ Z : Build i.2, Nonempty (Bloom Z.W r))

theorem geometric_sound (r : ContactPolicy) {w : Word} (h : geometricTable r w) :
    Source.Table.canonical w ∧ Source.Wire.tableReach w := by
  obtain ⟨i,rfl,Z,hZ⟩ := h
  exact ⟨⟨i,rfl⟩,(Source.Wire.table_iff i.2).mpr ((Z.bloom_iff r).mp hZ)⟩

theorem geometric_reject (r : ContactPolicy) {w : Word} (hw : ¬ Source.Table.canonical w) :
    ¬ geometricTable r w :=
  fun h => hw (geometric_sound r h).1

theorem exact_input (Z : Build I) (r : ContactPolicy) :
    geometricTable r (Source.Wire.wiring I) ↔ Nonempty (Bloom Z.W r) := by
  constructor
  · intro h
    exact (Z.bloom_iff r).mpr ((Source.Wire.table_iff I).mp (geometric_sound r h).2)
  · exact fun h => ⟨⟨n,I⟩,rfl,Z,h⟩

theorem geometric_rules (r s : ContactPolicy) : geometricTable r = geometricTable s := by
  have step (a b : ContactPolicy) (w : Word) (h : geometricTable a w) :
      geometricTable b w := by
    obtain ⟨i,he,Z,hZ⟩ := h
    exact ⟨i,he,Z,(Z.invariant Z a b).mp hZ⟩
  exact funext fun w => propext ⟨step r s w,step s r w⟩

theorem decision :
    ∃ M : Machine, TapeSpace.PolynomialSpaceMachine M ∧
      ∀ i : NCLWord.Input, ∀ Z : Build i.2, ∀ r : ContactPolicy,
        (Accepts M (Source.Wire.wiring i.2) ↔ Nonempty (Bloom Z.W r)) := by
  obtain ⟨M,h,ok⟩ := decide_built
  exact ⟨M,h,fun i Z r => (ok i Z).1.trans (Z.yes.trans (Z.bloom_iff r).symm)⟩

theorem geometric_spec (build : StaticExistence) (r : ContactPolicy) :
    geometricTable r = fun w => Source.Table.canonical w ∧ Source.Wire.tableReach w := by
  funext w
  apply propext
  refine ⟨geometric_sound r,?_⟩
  rintro ⟨⟨i,rfl⟩,h⟩
  obtain ⟨Z⟩ := build i
  exact (exact_input Z r).mpr ((Z.bloom_iff r).mpr ((Source.Wire.table_iff i.2).mp h))

theorem geometric_exact (build : StaticExistence) (r : ContactPolicy) (J : SingleCut.Instance n) :
    geometricTable r (Source.Wire.wiring J) ↔ J.canReverse := by
  obtain ⟨Z⟩ := build ⟨n,J⟩
  exact (exact_input Z r).trans (Z.bloom_iff r)

theorem geometric_complete (build : StaticExistence) (r : ContactPolicy) :
    TapeSpace.InPSPACE (geometricTable r) ∧
      ∀ A, TapeSpace.InPSPACE A → PolyRed A (geometricTable r) := by
  rw [geometric_spec build r]
  exact Source.Table.canonical_complete

theorem geometric_decision (build : StaticExistence) :
    ∃ M : Machine, TapeSpace.PolynomialSpaceMachine M ∧
      (∀ r : ContactPolicy, ∀ w, Accepts M w ↔ geometricTable r w) ∧
      ∀ i : NCLWord.Input, ∀ Z : Build i.2, ∀ r : ContactPolicy,
        (Accepts M (Source.Wire.wiring i.2) ↔ Nonempty (Bloom Z.W r)) := by
  obtain ⟨M,h,ok⟩ := Source.Table.canonical_complete.1
  have all (r : ContactPolicy) (w : Word) : Accepts M w ↔ geometricTable r w := by
    rw [geometric_spec build r]
    exact (ok w).symm
  exact ⟨M,h,all,fun i Z r => (all r _).trans (exact_input Z r)⟩

#print axioms FreeNet.Program.Build.bloom_iff
#print axioms FreeNet.Program.Build.geometry
#print axioms FreeNet.Program.Build.exact_motion
#print axioms FreeNet.Program.exact_input
#print axioms FreeNet.Program.decision
#print axioms FreeNet.Program.geometric_complete
#print axioms FreeNet.Program.geometric_decision

end FreeNet.Program
end
