import SolverFanJoint
import SolverFanJointAxis

noncomputable section
namespace TriangleTree.Blade.Joint
open SaddleKin (V add coords sm sq)
open SaddleShell (Point)
open FreeNet (Spin turnAt)
open FreeNet.Distributed.Twelve.Hinge

def line (d o : V) (t : ℝ) : Point := coords (add o (sm t d))

variable {U : Type} [TopologicalSpace U] [PreconnectedSpace U]
    {E F : U → SaddleShell.Placement} {d o : V} {t u : ℝ} {s : U} {z : Spin}

theorem extract (ce : ContinuousAtPoints E) (cf : ContinuousAtPoints F)
    (p : 0 < sq d) (h : t ≠ u)
    (a : ∀ x, (E x).f (line d o t) = (F x).f (line d o t))
    (b : ∀ x, (E x).f (line d o u) = (F x).f (line d o u))
    (valid : FreeNet.Spin.valid d z)
    (origin : ∀ q : V, (F s).f (coords q) = (E s).f (coords (turnAt d z o q))) :
    ∃ f : U → Spin, Continuous f ∧ f s = z ∧
      ∀ x, FreeNet.Spin.valid d (f x) ∧ ∀ q : V,
        (F x).f (coords q) = (E x).f (coords (turnAt d (f x) o q)) := by
  obtain ⟨n,nz,perp⟩ := General.perpendicular d
  let L : General.Direction := ⟨o,d,n,p,nz,perp⟩
  let A := motion E ce
  let B := motion F cf
  have glued : General.shares L A B := ⟨t,u,h,fun x => (a x).symm,fun x => (b x).symm⟩
  have ini : General.describes L A B s z := fun q => origin (SaddleKin.Frame.xyz q)
  refine ⟨General.spinAt L A B,General.spinAt_cont L A B,
    (General.at_origin L A B valid ini).1,fun x => ?_⟩
  obtain ⟨v,e⟩ := General.recovered L A B glued valid ini x
  exact ⟨v,fun q => e (coords q)⟩

#print axioms extract
end TriangleTree.Blade.Joint
