import DevelopInside

noncomputable section
namespace FiniteDrawing
open SaddleShell ExplicitFile
variable {F G : Type} {D : Data F} {E : Data G} {r : ContactPolicy} {s : Bool}

theorem Same.strict_pull (Z : Same D E) {M : Motion E r} (h : M.Strict) :
    (Z.pull M).Strict := by
  intro d e p hp q hq t ht pt
  rw [Z.polygon_eq] at hp hq
  exact h _ _ _ hp _ hq t ht pt

theorem Same.transfer (Z : Same D E) (h : feasible E r s) : feasible D r s := by
  obtain ⟨M,m⟩ := h
  exact ⟨Z.pull M,fun b => Z.strict_pull (m b)⟩

theorem Same.equivalent (Z : Same D E) : feasible D r s ↔ feasible E r s :=
  ⟨Z.flip.transfer,Z.transfer⟩
end FiniteDrawing

namespace FreeNet.Distributed.Twelve.Model
open SaddleShell SaddleShell.DividerMotion FiniteDrawing ExplicitFile
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512
variable {n : ℕ} {I : SingleCut.Instance n} (B : Model I)

structure Presents (D : Data B.X.layout.Face) : Prop where
  includes : ∀ d, B.corners d ⊆ D d
  valid : ∀ d, ∀ v ∈ D d, v.1 ∈ B.X.polygon d ∧ v.2 = B.X.net d v.1

variable {B} {D : Data B.X.layout.Face} (Z : B.Presents D)
namespace Presents

include Z in
theorem hulls (d) : polygon D d = polygon B.corners d := by
  apply Set.Subset.antisymm
  · rw [B.whole]
    apply convexHull_min _ (B.geometry.faces d).1
    rintro _ ⟨v,hv,rfl⟩
    exact (Z.valid _ _ hv).1
  apply convexHull_mono
  apply Set.image_mono
  exact fun _ h => Z.includes d h

include Z in
theorem policy (r d e p q) : legal D r d e p q ↔ legal B.corners r d e p q := by
  cases r <;> simp only [legal,single,Z.hulls]

variable {r : ContactPolicy}
def restrict (M : Motion D r) : Motion B.corners r where
  send := M.send
  continuous d p hp := M.continuous d p ((Z.hulls d).symm ▸ hp)
  start d p hp := M.start d p ((Z.hulls d).symm ▸ hp)
  finish d v hv := M.finish d v (Z.includes d hv)
  rigid d p hp q hq := M.rigid d p ((Z.hulls d).symm ▸ hp) q ((Z.hulls d).symm ▸ hq)
  retains d e p hp hq := M.retains d e p ((Z.hulls d).symm ▸ hp) ((Z.hulls e).symm ▸ hq)
  safe d e p hp q hq t ht eq := (Z.policy _ _ _ _ _).mp
    (M.safe d e p ((Z.hulls d).symm ▸ hp) q ((Z.hulls e).symm ▸ hq) t ht eq)

def extend (M : Motion B.corners r) : Motion D r where
  send := M.send
  continuous d p hp := M.continuous d p ((Z.hulls d) ▸ hp)
  start d p hp := M.start d p ((Z.hulls d) ▸ hp)
  finish d v hv := (B.terminal_map M d _ (Z.valid d v hv).1).trans (Z.valid d v hv).2.symm
  rigid d p hp q hq := M.rigid d p ((Z.hulls d) ▸ hp) q ((Z.hulls d) ▸ hq)
  retains d e p hp hq := M.retains d e p ((Z.hulls d) ▸ hp) ((Z.hulls e) ▸ hq)
  safe d e p hp q hq t ht eq := (Z.policy _ _ _ _ _).mpr
    (M.safe d e p ((Z.hulls d) ▸ hp) q ((Z.hulls e) ▸ hq) t ht eq)

include Z in
theorem answer (r : ContactPolicy) (s : Bool) :
    feasible D r s ↔ feasible B.corners r s := by
  constructor
  · rintro ⟨M,m⟩
    refine ⟨Z.restrict M,fun b d e p hp q hq => ?_⟩
    exact m b d e p ((Z.hulls d).symm ▸ hp) q ((Z.hulls e).symm ▸ hq)
  rintro ⟨M,m⟩
  refine ⟨Z.extend M,fun b d e p hp q hq => ?_⟩
  exact m b d e p ((Z.hulls d) ▸ hp) q ((Z.hulls e) ▸ hq)

include Z in
theorem file {k : ℝ} (hk : k ≠ 0) {f : Mesh} (rows : Same (scale D k) (meshData f))
    (r : ContactPolicy) (s : Bool) :
    Occurrence.Affine.onWord r s (Binary.code (make f)) ↔ B.staticInput.data.Blooms (Model.policy r s) :=
  (integer_iff _ _ _).trans (rows.equivalent.symm.trans ((transport hk).trans
    ((Z.answer _ _).trans (B.all_conventions _ _))))

#print axioms answer
#print axioms file
end Presents
end FreeNet.Distributed.Twelve.Model
