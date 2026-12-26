import SolverBookSpine

noncomputable section
namespace TriangleTree.Book.Clear
open FreeNet.Distributed.Twelve hiding reach
open SaddleKin SaddleMount SaddleMount.DividerPose
open Attach Backbone Real
open scoped Classical
set_option maxHeartbeats 610000
set_option synthInstance.maxSize 512
variable {a b p q : V} {r θ : ℝ}

def swing (a b : V) (θ : ℝ) : Pivot :=
  ⟨direction a b,a,sin θ,cos θ⟩

theorem fixed (a b : V) (θ : ℝ) :
    (swing a b θ).move a = a ∧ (swing a b θ).move b = b := by
  constructor <;> apply pivot_pin <;> ext <;>
    simp only [Pivot.first,swing,direction,sm,cross,sub] <;> ring

theorem still (a b p : V) : (swing a b 0).move p = p := by
  ext <;> simp [swing,Pivot.move,transform,sub,sm,add]

theorem swing_cont {X : Type} [TopologicalSpace X] {t : X → ℝ} {P : X → SaddleShell.Point}
    (a b : V) (ht : Continuous t) (hp : Continuous P) :
    Continuous fun x => coords ((swing a b (t x)).move (SaddleKin.point (P x))) := by
  simp only [swing,Pivot.move,coords,add,sm,SaddleKin.point,transform,cross,sub]
  fun_prop

private theorem norm_expansion (d w : V) (u v : ℝ) :
    SaddleKin.sq (transform d u v w) =
      SaddleKin.sq w + (u^2 + SaddleKin.sq d*v^2 - 2*v)*SaddleKin.sq (cross d w) := by
  simp only [SaddleKin.sq,dot,transform,add,sm,cross]
  ring

theorem differences (a b p q : V) (θ : ℝ) :
    sub ((swing a b θ).move p) ((swing a b θ).move q) =
      transform (direction a b) (sin θ) (1-cos θ) (sub p q) := by
  ext <;> simp only [sub,swing,Pivot.move,transform,add,sm,cross] <;> ring

theorem rigid (h : Backbone r a b) (θ : ℝ) (p q : V) :
    SaddleKin.sq (sub ((swing a b θ).move p) ((swing a b θ).move q)) =
    SaddleKin.sq (sub p q) := by
  rw [differences,norm_expansion,h.unit,
    show sin θ ^ 2 + 1 * (1-cos θ)^2 - 2*(1-cos θ) = 0 by linarith only [sin_sq_add_cos_sq θ],
    zero_mul,add_zero]

def opened (h : Backbone r a b) (θ : ℝ) : SaddleShell.Placement where
  f p := coords ((swing a b θ).move (SaddleKin.point p))
  cont := swing_cont _ _ continuous_const continuous_id
  rigid p q := by rw [Regular.sq_eq,Regular.sq_eq]; exact rigid h θ _ _
  affine p q u := by
    rw [Regular.mix_eq,move_mix]
    exact congrArg coords (Regular.mix_eq (coords ((swing a b θ).move (SaddleKin.point p)))
      (coords ((swing a b θ).move (SaddleKin.point q))) u).symm

theorem opened_apply (h : Backbone r a b) (θ : ℝ) (p : V) :
    (opened h θ).f (coords p) = coords ((swing a b θ).move p) := rfl

#print axioms opened
end TriangleTree.Book.Clear
