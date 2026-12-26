import SolverShellShiftFlags

namespace TriangleTree.Comparisons.Local
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000

open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity
open FiniteDrawing.Compile.Serial (Computes)
variable {X : Type} {s : X → Word}

variable {H : Type} [Fintype H] {P : X → H → Prop}
  (test : ∀ i, Flag s (fun x => P x i))

include test

private theorem same (b : H → Bool) :
    Flag s (fun x => (fun i => decide (P x i)) = b) := by
  have check (l : Finset H) : Flag s (fun x => ∀ i ∈ l, decide (P x i) = b i) := by
    induction l using Finset.induction_on with
    | empty => exact (Flag.yes s).iff (by simp)
    | @insert i l _ ih =>
      have u : Flag s (fun x => decide (P x i) = b i) := by
        cases e : b i
        · exact (test i).neg.iff (by simp)
        · exact (test i).iff (by simp)
      exact (u.both ih).iff fun x => by simp
  exact (check univ).iff fun x => by simp [funext_iff]

theorem finite_read {f : X → ℕ}
    (agree : ∀ x y, (∀ i, P x i ↔ P y i) → f x = f y) : Count s f := by
  let code (x : X) := fun i => decide (P x i)
  let reply (b : H → Bool) := if h : ∃ x, code x = b then f h.choose else 0
  have one (x) : reply (code x) = f x := by
    have p : ∃ y, code y = code x := ⟨x,rfl⟩
    rw [show reply (code x) = f p.choose from dite_eq_left p]
    apply agree
    intro i
    have e : decide (P p.choose i) = decide (P x i) := congrFun p.choose_spec i
    exact (decide_eq_true_iff.symm.trans ((congrArg (· = true) e).to_iff.trans decide_eq_true_iff))
  have sum := Count.finite (s:=s)
    (fun x b => if code x = b then reply b else 0)
    (fun b => Count.branch (P:=fun x => code x = b) (same test b).run
      (Count.const s _) (Count.const s 0)) univ
  exact sum.change fun x => by simp [one]

#print axioms finite_read
end
end TriangleTree.Comparisons.Local
