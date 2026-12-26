import StripAttemptRead
import StripPositiveReady

noncomputable section
namespace PairedInteger.Strip.Topology.Assembly
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Schedule (build)
open FreeNet.Distributed.Twelve.Hinge FreeNet.Distributed.Twelve.Hinge.Attempts
open SaddleMount.Strip.Source (explicit_scale sourceRadius)
open SaddleShell SaddleShell.DividerMotion SaddleShell.ActualFaces
open scoped Classical
set_option maxHeartbeats 750000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {n : ℕ} {I : SingleCut.Instance n} {ε M μ η δ u : ℝ}
    (A : Assembly I) (g : A.blueprint.Good μ η δ)
    (X : DividerTree.Slabs.Actual (build I).D.mount g.tree)

variable {m R : ℝ}

local instance : PreconnectedSpace Time :=
  isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc

theorem backward (start : g.tree.Safe 0) (last : g.tree.Safe 1)
    (h : Attempts.Budget (build I) (explicit_scale I) m R M ε)
    (p : Pins (build I) (explicit_scale I) A.surface m M ε)
    (a : Near (build I) (explicit_scale I) A.surface)
    (k : Landing (sourceRadius (SaddleMount.Strip.Source.wire I)) M ε (fun y => (X.dock.frame y).2.1))
    {r : Drawing.Rule} (yes : X.snapshot.data.Blooms r) : I.canReverse := by
  rw [← X.blooms_static] at yes
  obtain ⟨W,w⟩ := yes
  have z := A.read g X last W (X.weakest g.physical start last W w)
  apply z.necessary h p a _ _ _ k
  · intro i
    rw [← A.realFront g X i]
    exact (X.faces g.physical _).1
  · intro i
    rw [← A.realFront g X i]
    exact (X.faces g.physical _).2.1
  · intro x y t
    have eq := TriangleTree.Book.Jacket.affine_of_rigid X.dock.rigid x y t
    dsimp only
    rw [eq]
    rfl

namespace Aligned
open SaddleMount.Strip.Positive (Setup)
variable {A} {B : Setup (build I) (explicit_scale I) ε M}
    (a : Aligned A B) (b : SaddleMount.Strip.Positive.Budget (build I) (explicit_scale I) ε M η)
    {d : ℝ}

theorem equivalent
    (h : Attempts.Budget (build I) (explicit_scale I) m R M d)
    (p : Pins (build I) (explicit_scale I) A.surface m M d)
    (n : Near (build I) (explicit_scale I) A.surface)
    (k : Landing (sourceRadius (SaddleMount.Strip.Source.wire I)) M d
      (fun y => ((B.F (Scheme.root I)).basis y).2.1)) :
    let X := A.routing.shell g (a.landing b)
    Valid g.tree.solid g.tree.skin X.polygon ∧ X.layout.IsTree ∧ X.StrictDrawing ∧
    (∀ f, X.degree f ≤ 12) ∧
    Fintype.card X.layout.Face ≤ 14 * (1 + 2*groups I + Fintype.card (Blade I)) ∧
    ∀ rule, I.canReverse ↔ X.snapshot.data.Blooms rule := by
  obtain ⟨s,t,u,v,w,y⟩ := a.ready b g
  refine ⟨s,t,u,v,w,fun r => ⟨fun i => y i r,?_⟩⟩
  exact A.backward g (A.routing.shell g (a.landing b))
    (g.safe (a.safe b (.inl rfl))) (g.safe (a.safe b (.inr rfl))) h p n k

#print axioms equivalent
end Aligned
end PairedInteger.Strip.Topology.Assembly
end
