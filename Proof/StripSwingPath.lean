import StripSwingJoint
import StripTopologySample
import SolverPairedWalk
import DevelopPath
noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open FreeNet.Distributed.Twelve.Hinge
open SaddleMount.Strip.Source (explicit_scale wire sourceBits sourceRadius)
open SaddleShell SaddleShell.DividerMotion
open SaddleMount.Strip.Positive (Setup)
open ShellScale (tiny tiny_pos tiny_anti tiny_le_one)
open scoped Classical
set_option maxHeartbeats 520000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m} {j k : ℕ} {ε M : ℝ}

open SaddleMount.EffectivePlane (Plane residual lift)
open SaddleMount.ExplicitNormal (dot)
def pinIndex (i : Tile J) : Fin (sideCount J i) :=
  ⟨(sides J i).2 % sideCount J i,Nat.mod_lt _ (by have := (sizes J i).1; omega)⟩

def layer (r : Bool) : ℚ := if r then 1 else 0

namespace Pattern.Coating
variable {P : Pattern J} (H : P.Coating k) {μ η δ : ℝ}
  (wd : width μ = rimWidth k) (dp : depth μ = (rimDepth k : ℝ))
  (g : P.assembly.blueprint.Good μ η δ)

def pivot (r : Bool) (i : Tile J) : SaddleMount.Develop.Hinge :=
  ⟨H.pointAt i (pinIndex i) (layer r), (H.base i).1, (H.base (parent J i)).1⟩

def route (r : Bool) (i : Tile J) := (Paired.steps (build J) i).map (H.pivot r)

theorem own (i : Tile J) (h : i ≠ Scheme.root J) (z : ℚ) :
    H.adjacent i (pinIndex i) z = H.shifted (parent J i) z := by
  have l : linked J i (pinIndex i).val = some i := by
    change linked J i ((sides J i).2 % sideCount J i) = some i
    rw [Nat.mod_eq_of_lt (incidence J i h).2.2.1]
    exact linked_iff.mpr (branch h).2
  simp only [adjacent,l,ite_true]

include wd dp g
theorem axisPoint (i : Tile J) (h : i ≠ Scheme.root J) (r : Bool) :
    let o := lift (H.pointAt i (pinIndex i) (layer r))
    residual (H.base (parent J i)) o = -Joint.dy (depth μ) r ∧
      residual (H.base i) o = -Joint.dy (depth μ) r := by
  have t := (H.read wd dp g i (pinIndex i) (layer r)).1
  obtain ⟨a,b,_⟩ := SaddleMount.EffectivePlane.incidence t
  have e (v : Tile J) (x : Vec)
      (u : dot x (H.shifted v (layer r)).1 = (H.shifted v (layer r)).2) :
      residual (H.base v) (lift x) = -Joint.dy (depth μ) r := by
    have z : residual (H.shifted v (layer r)) (lift x) = 0 := by
      rw [SaddleMount.EffectivePlane.residual,SaddleMount.EffectivePlane.lift_dot,u,sub_self]
    rw [shifted,Seam.residual_offset] at z
    rw [sub_eq_zero.mp z,dp]
    cases r <;> simp [layer,Joint.dy]
  have u := H.own i h (layer r)
  rw [u] at a b
  dsimp only [pointAt,sample]
  rw [u]
  exact ⟨e _ _ b,e _ _ a⟩

#print axioms axisPoint
end Pattern.Coating
end PairedInteger.Strip.Topology
end
