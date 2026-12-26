import SolverPairedSupports
import SolverPairedJoints
import SolverProductLinear

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity SaddleShell SaddleShell.DividerMotion
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open FiniteDrawing.Compile.Serial (Computes)
set_option maxHeartbeats 500000

def slope (w : Transmission) :=
  |w.other.det w.outgoing| / |w.hinge.det w.incoming|

def offset (μ : ℝ) (w : Transmission) :=
  w.send (inset w.ψ (depth μ) (depth μ)) 0

theorem send_read (μ t : ℝ) (w : Transmission) :
    w.send (inset w.ψ (depth μ) (depth μ)) t = slope w * t + offset μ w := by
  unfold slope offset Transmission.send EndShift.adjust EndShift.run
  ring

section
variable {ι : Type} (R : Prescriptions ι)

def chain (i : ι) : List Transmission :=
  match _e : R.source i with
  | none => []
  | some (j,w) => chain j ++ [w]
termination_by R.level i
decreasing_by exact R.down i j w _e

theorem profile (i : ι) (μ : ℝ) :
    R.shift i μ = (chain R i).foldl (fun t w => slope w * t + offset μ w) (width μ) := by
  rw [chain]
  cases e : R.source i with
  | none => exact R.unprescribed e μ
  | some v =>
    rcases v with ⟨j,w⟩
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [← profile j μ,R.transmitted e,send_read]
termination_by R.level i
decreasing_by exact R.down i j w e
end

variable {Ω : Type} {s : Ω → Word} {μ : Ω → ℝ} {w : Ω → Transmission}

structure Transfer (s : Ω → Word) (w : Ω → Transmission) : Prop where
  hinge : Normal s (fun x => (w x).hinge)
  incoming : Normal s (fun x => (w x).incoming)
  other : Normal s (fun x => (w x).other)
  outgoing : Normal s (fun x => (w x).outgoing)
  phase : Angle s (fun x => (w x).ψ)

theorem Transfer.multiplier (h : Transfer s w) : Scalar s (fun x => slope (w x)) :=
  (magnitude (h.other.det h.outgoing)).div (magnitude (h.hinge.det h.incoming))

theorem Transfer.translation (h : Transfer s w) (k : Scalar s μ) :
    Scalar s (fun x => offset (μ x) (w x)) := by
  have D := h.phase.inset_read ((k.pow 10).pow 2)
  have t := ((Scalar.zero s).add (D.mul (h.hinge.dot h.incoming))).div
    (magnitude (h.hinge.det h.incoming))
  exact (t.mul (magnitude (h.other.det h.outgoing))).sub (D.mul (h.other.dot h.outgoing))

theorem chain_read {A : Ω → Type} {c : ∀ x, A x → Word} {l : ∀ x, List (A x)}
    (f : ∀ x, A x → Transmission) (k : Scalar s μ)
    (labels : Computes s (fun x => encodeList ((l x).map (c x))))
    (steps : Transfer (Computes.extend s c) (fun y => f y.1 y.2))
    {ι : Ω → Type} (R : ∀ x, Prescriptions (ι x)) (i : ∀ x, ι x)
    (eq : ∀ x, (l x).map (f x) = chain (R x) (i x)) :
    Scalar s (fun x => (R x).shift (i x) (μ x)) := by
  apply (linear_run (c:=c) (l:=l) (fun x a => slope (f x a))
    (fun x a => offset (μ x) (f x a)) labels steps.multiplier
    (steps.translation (k.lift Sigma.fst (Computes.outer s c))) (k.pow 10)).change
  intro x
  rw [profile,← eq,List.foldl_map]
  rfl

#print axioms profile
#print axioms chain_read
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
