import StripPositiveAssembly

noncomputable section
namespace PairedInteger.Strip.Topology.Assembly
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Schedule (build)
open SaddleMount.Strip.Source (explicit_scale)
open SaddleMount.Strip.Positive
open SaddleShell (Point UnitRange)
open SaddleShell.DividerMotion
open DividerTree.Slabs
open scoped Classical
set_option maxHeartbeats 540000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {n : ℕ} {I : SingleCut.Instance n} {ε M μ η δ u : ℝ}
    {B : Setup (build I) (explicit_scale I) ε M} {A : Assembly I}
namespace Aligned
variable (a : Aligned A B) (b : Budget (build I) (explicit_scale I) ε M η)
    (g : A.blueprint.Good μ η δ)

include b in
def shell : Shell B μ (depth μ) η where
  plate := g.plate
  noBridge := A.blueprint.fixed_other
  fit i j e := reframe (g.fit e) (a.atJoint (direct _ _) e).1.symm (a.atJoint (direct _ _) e).2.symm
  far := g.far
  traced i P p := a.traced i P (by rw [g.front i] at p; exact p)
  spare := A.rootEdge
  fixed := A.blueprint.fixed_hub
  equal k h := (g.hub_free k h).trans (g.hub_free _ ((g.positive _ _).mpr A.blueprint.bridge)).symm
  bridge := (g.bridge (a.landing b)).root

theorem same_snapshot :
    (A.routing.shell g (a.landing b)).snapshot = (a.shell b g).fixedInput b := by
  refine Snapshot.eq _ _ rfl rfl rfl ?_
  funext i rear P
  exact same (a.path (direct _ _) i) (.inr rfl) (depth μ) rear P

theorem valid : Valid g.tree.solid g.tree.skin (A.routing.shell g (a.landing b)).polygon :=
  A.actual g (a.safe b (.inl rfl)) (a.landing b)

theorem strict_drawing : (A.routing.shell g (a.landing b)).StrictDrawing :=
  (A.routing.shell g (a.landing b)).strict (g.safe (a.safe b (.inl rfl))) (g.safe (a.safe b (.inr rfl)))

theorem positive (yes : I.canReverse) :
    ∀ rule, (A.routing.shell g (a.landing b)).snapshot.data.Blooms rule := by
  have h : (A.routing.shell g (a.landing b)).snapshot.data.Blooms .strict := by
    rw [a.same_snapshot b g]
    exact (a.shell b g).strict b yes
  let X := A.routing.shell g (a.landing b)
  rw [← X.blooms_static] at h
  obtain ⟨M,h⟩ := h
  intro rule
  rw [← X.blooms_static]
  exact ⟨M,X.strongest g.physical (g.safe (a.safe b (.inl rfl))) (g.safe (a.safe b (.inr rfl))) M h rule⟩

theorem ready :
    let X := A.routing.shell g (a.landing b)
    Valid g.tree.solid g.tree.skin X.polygon ∧ X.layout.IsTree ∧ X.StrictDrawing ∧
    (∀ f, X.degree f ≤ 12) ∧
    Fintype.card X.layout.Face ≤ 14 * (1 + 2*groups I + Fintype.card (Blade I)) ∧
    (I.canReverse → ∀ rule, X.snapshot.data.Blooms rule) :=
  let X := A.routing.shell g (a.landing b)
  ⟨a.valid b g,X.layout.tree,a.strict_drawing b g,X.twelve (A.twelve g),
    X.linear (A.twelve g),a.positive b g⟩

#print axioms same_snapshot
#print axioms ready
end Aligned
end PairedInteger.Strip.Topology.Assembly
end
