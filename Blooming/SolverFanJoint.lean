import DividerReadAxis
import SolverFanPreimage
import SolverSpineMoving

noncomputable section
namespace TriangleTree.Blade.Joint
open SaddleShell (Point)
open Book.Spine (ip cont_ip)

variable {U : Type} [TopologicalSpace U]

def ContinuousAtPoints (E : U → SaddleShell.Placement) : Prop :=
  ∀ p, Continuous fun x => (E x).f p

private theorem read (E : SaddleShell.Placement) (p v : Point) :
    ip (E.f v - E.f 0) (p - E.f 0) = ip v (source E p) := by
  have h := E.polarized v (source E p) 0
  rw [source_spec] at h
  change ip (E.f v - E.f 0) (p - E.f 0) = ip (v - 0) (source E p - 0) at h
  rwa [sub_zero,sub_zero] at h

theorem source_eq (E : SaddleShell.Placement) (p : Point) :
    source E p =
      (ip (E.f (1,0,0) - E.f 0) (p - E.f 0),
       ip (E.f (0,1,0) - E.f 0) (p - E.f 0),
       ip (E.f (0,0,1) - E.f 0) (p - E.f 0)) := by
  rw [read,read,read]
  simp [ip]

theorem source_cont {E : U → SaddleShell.Placement} {p : U → Point}
    (ce : ContinuousAtPoints E) (cp : Continuous p) :
    Continuous fun x => source (E x) (p x) := by
  simp_rw [source_eq]
  have c (v : Point) := cont_ip ((ce v).sub (ce 0)) (cp.sub (ce 0))
  exact (c (1,0,0)).prodMk ((c (0,1,0)).prodMk (c (0,0,1)))

def homeo (E : SaddleShell.Placement) : Point ≃ₜ Point where
  toFun := E.f
  invFun := source E
  left_inv := source_cancel E
  right_inv := source_spec E
  continuous_toFun := E.cont
  continuous_invFun := source_cont (E := fun _ : Point => E) (p := id)
    (fun _ => continuous_const) continuous_id

def motion (E : U → SaddleShell.Placement) (ce : ContinuousAtPoints E) :
    FreeNet.Distributed.Twelve.Hinge.Placement U where
  f x := homeo (E x)
  rigid x := (E x).rigid
  cont := ce
  back _ cp := source_cont ce cp

end TriangleTree.Blade.Joint
