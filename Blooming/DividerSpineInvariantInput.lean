import DividerSpineInvariantSnapshot
import DividerSpineShell
import DividerDrawing

noncomputable section
namespace FreeNet.Distributed
open SaddleShell SaddleShell.DividerMotion Real
open scoped Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512

namespace DividerTree.Slabs
open Twelve
variable {q : ℕ} {B : Type} {μ t : ℝ} {m : B → Support q}
  {R : Tree (Panel q B) μ t}

def Snapshot.data (X : Snapshot m μ t) : Drawing X.layout.Face :=
  ⟨X.polygon,X.layout.Adj,X.net⟩

theorem Actual.as_static (X : Actual m R) : X.data = X.snapshot.data := by
  unfold Actual.data Snapshot.data
  rw [funext X.polygon_eq,funext X.net_eq]
  rfl

theorem Actual.blooms_static (X : Actual m R) (r : Drawing.Rule) :
    X.data.Blooms r ↔ X.snapshot.data.Blooms r := by
  rw [X.as_static]
  exact Iff.rfl

theorem Actual.blooms_iff_snapshot {R' : Tree (Panel q B) μ t}
    (X : Actual m R) (Y : Actual m R') (e : X.snapshot = Y.snapshot) (r : Drawing.Rule) :
    X.data.Blooms r ↔ Y.data.Blooms r := by
  rw [X.blooms_static,Y.blooms_static,e]

end DividerTree.Slabs

namespace Twelve.Scheme
variable {n : ℕ} {I : SingleCut.Instance n} {r D μ η δ : ℝ}
    {Z : Scheme I} {S : Scale I r D}

def linearJoints (Z : Scheme I) (S : Scale I r D) (σ : ℝ)
    (s : ∀ i, Initial (Z.angle S σ (Front.dial r (home I)) i)) : Z.Joints S :=
  let a := Z.angle S σ (Front.dial r (home I))
  ⟨fun i => ⟨(Z.frame S i).basis,(Z.frame S i).rigid,a i,s i,
    fun u => (1-u)*a i + u*π,by fun_prop,by simp,by simp⟩,fun _ => rfl⟩

namespace Launch
variable (L : Z.Launch S)

def plain : Z.Joints S := Z.linearJoints S L.σ L.initial

theorem initial_at : L.plain.At 0 L.σ (Front.dial r (home I)) := fun i => (L.plain.get i).zero

theorem finish_at : L.plain.At 1 0 (Front.finish Z S) := by
  intro i
  rw [(L.plain.get i).finish,Z.end_angle]

def fixedEnd := L.plain.landing L.finish_at L.outer

def fixedShell (g : L.plain.build.Good μ L.η δ) := L.plain.routing.shell g L.fixedEnd

def input (g : L.plain.build.Good μ L.η δ) := (L.fixedShell g).snapshot

#print axioms input
end Launch
end Twelve.Scheme
end FreeNet.Distributed
