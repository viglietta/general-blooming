import SolverSmallMeasure

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

open Complexity FreeNet.Distributed.Twelve.ShellScale.Code
variable {X : Type} {s : X → Word}
open Set Filter Topology
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FiniteDrawing.Compile.Serial (Computes)
open Serial (Layout Listed list labels)
variable {A : X → Type} [∀ x, Layout (A x)] [∀ x, SerialTag (A x)]

open SaddleShell (Point)
open SaddleKin (point)
open Book.Development
open Book.Attach (PageData)
open Blade.Joint (Corner)
open Blade.Joint.Error (Close)
variable {p : X → Point} {f : X → Face}
set_option synthInstance.maxSize 512

variable {r : ∀ x, A x → Point} {g : ∀ x, A x → Face}

theorem upper_radii (L : Listed s A)
    (h : VectorData (Computes.extend s (labels A)) (fun y => point (r y.1 y.2))) :
    ∃ t, Scalar s t ∧ ∀ x, 0 < t x ∧ ∀ i, Close (r x i) (t x) := by
  let v := fun x i => 1/(1+radius (r x i))
  have pos (x) (i) : 0 < v x i :=
    one_div_pos.mpr (add_pos_of_pos_of_nonneg one_pos (limit _).nonneg)
  have w := radius_read (p:=fun y : Sigma A => r y.1 y.2) h
  obtain ⟨b,u,k⟩ := bundle (r:=v) L pos ((Scalar.one _).div ((Scalar.one _).add w))
  refine ⟨_,(Scalar.one s).div u,fun x => ⟨one_div_pos.mpr (k x).1,fun i => ?_⟩⟩
  have c := one_div_lt_one_div_of_lt (k x).1 ((k x).2 i)
  unfold v at c
  rw [one_div_one_div] at c
  exact (limit _).widen ((lt_one_add _).trans c).le

variable (L : Listed s A)
    (h : PageData (Computes.extend s (labels A)) (fun y => g y.1 y.2))
    (z : ∀ x i, 0 < Book.Spine.size (g x i))

include L h z
theorem lower_normal :
    ∃ t, Scalar s t ∧ ∀ x, 0 < t x ∧ ∀ i, t x < radius (normal (g x i)) :=
  bundle (r:=fun x i => radius (normal (g x i))) L (fun x i => normal_pos (z x i))
    (normal_read h)

theorem lower_edge (c d : Corner) (a : c ≠ d) :
    ∃ t, Scalar s t ∧ ∀ x, 0 < t x ∧ ∀ i, t x < radius (c.get (g x i) - d.get (g x i)) :=
  bundle (r:=fun x i => radius (c.get (g x i) - d.get (g x i))) L
    (fun x i => distinct_ray (z x i) a) (ray_read h c d)

#print axioms upper_radii
#print axioms lower_normal
#print axioms lower_edge

end TriangleTree.SmallTest
