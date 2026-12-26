import SolverBookAperture
import SolverBookShut
import Spin

noncomputable section
namespace TriangleTree.Blade.Joint
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing Book.Attach Book.Clear
open Book.Attach.Backbone
open SaddleShell (Placement)
open Crossing (transport placed)
open SaddleKin (V coords point sub add sm Q cross)
open scoped Classical
set_option synthInstance.maxSize 512
set_option maxHeartbeats 440000

variable {r : ℝ} {a b p : V}

theorem depth_spin (u : Front.depth r a = 0) (v : Front.depth r b = 0)
    (w : Front.depth r p = 0) (z : Spin) :
    Front.depth r (turnAt (direction a b) z a p) =
      -z.1 * (1+2*(r^10)^2) * (1 / span a b * projected a b p) := by
  have e := rotate_depth (tangent_axis u v) (tangent_diff u w) z.1 z.2
  have f : (cross (direction a b) (sub p a)).z = 1 / span a b * projected a b p := by
    simp only [direction,sm,cross,projected]
    ring
  dsimp only at e
  rw [f] at e
  simp only [Front.depth,Q] at u
  simp only [turnAt,Front.depth,Q,add]
  linarith only [u,e]

theorem hub_depth (u : Front.depth r a = 0) (v : Front.depth r b = 0)
    (w : Front.depth r p = 0) (c : Weights) :
    Front.depth r (point ((hub a b p).atPoint c)) = 0 := by
  simp only [Front.depth,Q] at u v w
  simp only [Face.atPoint,hub,Front.depth,Q,point,coords,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linear_combination c.a*w + c.b*u + (1-c.a-c.b)*v

variable {k : ℕ} (I : SingleCut.Instance k)
    (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))
    {s t : ℝ} {E F : Placement} {z : Spin}

theorem flat_zero
    (move : ∀ q : V, F.f (coords q) = E.f (coords (turnAt
      (direction (footL I S) (footR I T)) z (footL I S) q)))
    (inPlane : ∃ w, (transport F (coverL I S T s t)).apex =
      (transport E (coverR I S T s t)).atPoint w) :
    z.1 = 0 := by
  obtain ⟨w,h⟩ := inPlane
  rw [placed] at h
  change F.f (coords (topL I S)) = _ at h
  rw [move] at h
  have a : Front.depth r (footL I S) = 0 := vertex_on _ _ _ _
  have b : Front.depth r (footR I T) = 0 := vertex_on _ _ _ _
  have l : Front.depth r (topL I S) = 0 := vertex_on _ _ _ _
  have g : Front.depth r (topR I T) = 0 := vertex_on _ _ _ _
  have eq := E.injective h
  have e := congrArg (fun x => Front.depth r (point x)) eq
  change Front.depth r (turnAt (direction (footL I S) (footR I T)) z
    (footL I S) (topL I S)) = Front.depth r (point ((coverR I S T s t).atPoint w)) at e
  have d : Front.depth r (point ((coverR I S T s t).atPoint w)) = 0 :=
    hub_depth (trim_plane a b s) (trim_plane a b t) g w
  rw [depth_spin a b l,d] at e
  have n := mul_ne_zero (one_div_ne_zero (binding I S T).positive.ne') (same_side I S T).1.ne
  exact neg_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right n)).resolve_right
    (by positivity))

#print axioms flat_zero
end TriangleTree.Blade.Joint
