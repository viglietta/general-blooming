import SolverPairedRaw

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity
open DividerSpine (Sheet)
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

variable {Ω : Type} {s : Ω → Word} {A : Ω → Sheet}
  {v : ∀ x, (A x).outline.Vertex} {k l : ∀ x, (A x).original.Edge}

def Resolve (s : Ω → Word) (A : Ω → Sheet) (v : ∀ x, (A x).outline.Vertex)
    (k : ∀ x, (A x).original.Edge) : Prop :=
  ∀ g : ∀ x, (A x).original.Edge → ℝ,
    (∀ j, Read s A v j → Scalar s (fun x => g x (j x))) → Scalar s (fun x => g x (k x))

theorem Read.resolve (r : Read s A v k) : Resolve s A v k := fun _ d => d k r

namespace Resolve

theorem same (a : Resolve s A v k) (b : Resolve s A v l) :
    Scalar s (fun x => if k x = l x then 1 else 0) := by
  apply a (fun x i => if i = l x then 1 else 0)
  intro i u
  apply b (fun x j => if i x = j then 1 else 0)
  intro j w
  have h := u.same w
  apply (Scalar.choose h.run (Scalar.one s) (Scalar.zero s)).change
  intro x
  by_cases e : i x = j x <;> simp [e,List.headD]

theorem sides (a : Resolve s A v k) (f : ∀ x, (A x).original.Edge → SaddleShell.Side)
    (u : ∀ j, Read s A v j → SideData s (fun x => f x (j x))) :
    SideData s (fun x => f x (k x)) :=
  ⟨⟨a (fun x i => (f x i).a) (fun j h => (u j h).a),
    a (fun x i => (f x i).b) (fun j h => (u j h).b)⟩,
    a (fun x i => (f x i).h) (fun j h => (u j h).h),
    a (fun x i => (f x i).shift) (fun j h => (u j h).shift)⟩

theorem line (a : Resolve s A v k) (c : ChartData s (fun x => (A x).chart))
    (h : ShapeData s (fun x => (A x).outline) v) :
    SideData s (fun x => (A x).original.side (k x)) :=
  a.sides (fun x => (A x).original.side) (fun _ u => u.line c h)

theorem adjacent (a : Read s A v k) (c : ChartData s (fun x => (A x).chart))
    (h : ShapeData s (fun x => (A x).outline) v) (b : Bool) :
    Resolve s A v (fun x => (A x).original.angle (k x) b) := by
  let j := fun x => (index (A x) (v x)).symm (k x)
  have l := Read.atIndex A v (fun x => j x - 1) (Count.prevIndex h.size j a)
  have r := Read.atIndex A v (fun x => j x + 1) (Count.nextIndex h.size j a)
  have d (x) : (A x).number ((A x).outline.labels (v x) (j x)) = k x :=
    (index (A x) (v x)).apply_symm_apply (k x)
  have p (x) : index (A x) (v x) (j x - 1) =
      (A x).number ((A x).outline.prev ((A x).outline.labels (v x) (j x))) :=
    congrArg (A x).number ((A x).outline.labels_prev _ _)
  have q (x) : index (A x) (v x) (j x + 1) =
      (A x).number ((A x).outline.next ((A x).outline.labels (v x) (j x))) :=
    congrArg (A x).number ((A x).outline.labels_next _ _)
  intro g u
  cases b
  · apply (pick_pos c.det (fun x => (A x).chart.regular) (u _ l) (u _ r)).change
    intro x
    rcases (A x).chart.regular.lt_or_gt with e|e
    · rw [ite_eq_right e.not_gt,q,next_reversed _ e,d]; rfl
    · rw [ite_eq_left e,p,prev_forward _ e,d]; rfl
  · apply (pick_pos c.det (fun x => (A x).chart.regular) (u _ r) (u _ l)).change
    intro x
    rcases (A x).chart.regular.lt_or_gt with e|e
    · rw [ite_eq_right e.not_gt,p,prev_reversed _ e,d]; rfl
    · rw [ite_eq_left e,q,next_forward _ e,d]; rfl

#print axioms same
#print axioms adjacent
end Resolve
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
