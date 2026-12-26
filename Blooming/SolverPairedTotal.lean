import SolverPairedWeight
import SolverShellShiftFlags
import SolverShellShiftSeries

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity SaddleShell SaddleShell.DividerMotion
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 260000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

section
variable {ι : Type} (R : Blueprint ι) (μ : ℝ)
  (i : ι) (k : (R.panel i).Edge)

def contribution (j : ι) :=
  if R.hinge i k = some j then -inset (R.joint j).start (depth μ) (depth μ) else 0

theorem hinge_sum [Serial.Layout ι] (e : R.hinge i k ≠ none) :
    ((Serial.list ι).map (contribution R μ i k)).sum = R.value μ i k := by
  rw [← List.sum_toFinset _ (Serial.nodup ι)]
  cases u : R.hinge i k with
  | none => exact (e u).elim
  | some j =>
    have hj : j ∈ (Serial.list ι).toFinset := List.mem_toFinset.mpr (Serial.total j)
    rw [Finset.sum_eq_single_of_mem j hj]
    · simp [contribution,Blueprint.value,u]
    · intro l _ ne
      simp [contribution,u,Ne.symm ne]

end

variable {Ω : Type} {s : Ω → Word} {T : Ω → Type} [∀ x, Serial.Layout (T x)]
    [∀ x, SerialTag (T x)] (R : ∀ x, Blueprint (T x))
    (μ : Ω → ℝ) (i : ∀ x, T x) (k : ∀ x, ((R x).panel (i x)).Edge)

theorem charged_total (u : Serial.Listed s T)
    (e : ∀ x, (R x).hinge (i x) (k x) ≠ none)
    (price : ∀ {Y : Type} {v : Y → Word} (f : Y → Ω), Computes v (fun y => s (f y)) →
      ∀ j : ∀ y, T (f y), Computes v (fun y => Serial.code (j y)) →
      Flag v (fun y => (R (f y)).hinge (i (f y)) (k (f y)) = some (j y)) ∧
      Scalar v (fun y => -inset ((R (f y)).joint (j y)).start
        (depth (μ (f y))) (depth (μ (f y))))) :
    Scalar s (fun x => (R x).value (μ x) (i x) (k x)) := by
  let c := Serial.labels T
  let v := Computes.extend s c
  obtain ⟨l,r⟩ := price (Y:=Sigma T) (v:=v) Sigma.fst (Computes.outer s c)
    (fun y => y.2) (Computes.inner s c)
  have a : Scalar v (fun y => contribution (R y.1) (μ y.1) (i y.1) (k y.1) y.2) :=
    Scalar.branch (P:=fun y : Sigma T => (R y.1).hinge (i y.1) (k y.1) = some y.2)
      l.run r (Scalar.zero v)
  exact (Scalar.list_sum (c:=c) (l:=fun x => Serial.list (T x))
    (f:=fun x => contribution (R x) (μ x) (i x) (k x)) u.words a).change
    (fun x => hinge_sum _ _ _ _ (e x))

#print axioms charged_total
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
