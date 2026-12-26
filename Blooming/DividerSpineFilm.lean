import DividerSpineRead
import DividerFilm

noncomputable section
namespace FreeNet.Distributed.Twelve.Scheme.Joints
open SaddleShell SaddleShell.DividerMotion Hinge
open scoped Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r D μ η δ : ℝ}
    {Z : Scheme I} {S : Scale I r D} {U : Type} [TopologicalSpace U] {u v : U}
    (A : Z.Joints S) (g : A.build.Good μ η δ)
    (X : DividerTree.Slabs.Actual Z.D.mount g.tree)

def readFilm (f : X.layout.Face → U → Point → Point)
    (cont : ∀ d, ∀ P ∈ X.polygon d, Continuous fun t => f d t P)
    (rigid : ∀ d t, ∀ P ∈ X.polygon d, ∀ Q ∈ X.polygon d, sqDist (f d t P) (f d t Q) = sqDist P Q)
    (start : ∀ d, ∀ P ∈ X.polygon d, f d u P = P)
    (last : ∀ d, ∀ P ∈ X.polygon d, f d v P = X.net d P)
    (holds : ∀ d e, X.layout.Adj d e → ∀ P ∈ X.polygon d, P ∈ X.polygon e →
      ∀ t, f d t P = f e t P) : Film A u v where
  sheet i := {
    f := f (X.layout.base false i)
    rigid := by rw [← A.base_eq g X i]; exact rigid _
    cont := by rw [← A.base_eq g X i]; exact cont _ }
  home i P hp := start (X.layout.base false i) P (by rw [A.base_eq g X]; exact hp)
  endAt i x hx := (last (X.layout.base false i) _ (by rw [A.base_eq g X]; exact site_mem A (i:=i) hx)).trans
    (A.net_site g X i hx)
  along i j e p hi hj t := (holds _ _ (X.labels.front i j e) p
    (by change p ∈ X.polygon (X.layout.base false i); rw [A.base_eq]; exact hi)
    (by change p ∈ X.polygon (X.layout.base false j); rw [A.base_eq]; exact hj) t).symm

#print axioms readFilm
end FreeNet.Distributed.Twelve.Scheme.Joints
