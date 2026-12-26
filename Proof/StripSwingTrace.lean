import StripSwingPath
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
namespace Pattern.Coating
variable {P : Pattern J} (H : P.Coating k) {μ η δ : ℝ}
  (wd : width μ = rimWidth k) (dp : depth μ = (rimDepth k : ℝ))
  (g : P.assembly.blueprint.Good μ η δ)

include wd dp g
theorem one (i : Tile J) (h : i ≠ Scheme.root J) (r : Bool) (x : Vec) :
    lift ((H.pivot r i).act x) =
      (P.assembly.joint i).rotate (depth μ) r 1 (lift x) := by
  have a := Swing.directed (P.assembly.pair _ _ (incidence J i h).1)
    (H.frame _) (H.frame _) (H.unit _) (H.unit _)
  obtain ⟨l,v⟩ := H.axisPoint wd dp g i h r
  exact a.rotation r l v x

theorem unfold_route (r : Bool) (i : Tile J) (x : Vec) :
    lift (SaddleMount.Develop.applyPath (H.route r i) x) =
      DividerMotion.run (depth μ) r 1 (P.assembly.blueprint.path i) (lift x) := by
  by_cases h : i = Scheme.root J
  · subst i
    rw [route,Paired.steps,Scheme.walk_root,List.map_nil]
    rw [show Scheme.root J = P.assembly.blueprint.hub from rfl,P.assembly.blueprint.root]
    rfl
  have e := (incidence J i h).1
  have u : H.route r i = H.pivot r i :: H.route r (parent J i) := by
    rw [route,Paired.steps,Scheme.walk_edge _ _ _ e,List.map_cons]
    rfl
  rw [u,SaddleMount.Develop.applyPath,P.assembly.blueprint.path_eq _ _ e,DividerMotion.run]
  exact (unfold_route r (parent J i) _).trans
    (congrArg _ (H.one wd dp g i h r x))
termination_by (build J).grade i
decreasing_by exact ((build J).rank e).le

#print axioms unfold_route
end Pattern.Coating
end PairedInteger.Strip.Topology
end
