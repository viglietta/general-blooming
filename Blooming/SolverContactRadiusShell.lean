import SolverContactRadiusCap

namespace FiniteDrawing.FiniteZero.ContactRadius.Shell
open Complexity Bridge.Workspace LeanCanny.ETR Set
open SectionTerms (locus onVector applyAt slotTerm)
open FiniteDrawing.FiniteZero.Sweep (Regular Section fiber sat)
open Bridge.Emit (ones)
noncomputable section

variable {n : ℕ} {P : Term} {x y : Fin n → ℝ} {a b r u : ℝ}

def extra (n : ℕ) := applyAt n 0 0
def drop (z : Fin (n+1) → ℝ) (i : Fin n) := z i.succ
def up (x : Fin n → ℝ) (a : ℝ) : Fin (n+1) → ℝ :=
  Fin.cons (Real.sqrt (a - penalty 0 x)) x

theorem extra_space {X : Type} {s : X → Word} {n : X → ℕ} {P : X → Term}
    (hn : Space s (fun x => ones (n x))) (hp : Space s (fun x => (P x).toData.toBits)) :
    Space s (fun x => (extra (n x) (P x)).toData.toBits) :=
  SectionTerms.applyAt_space hn (Space.unaryConst s 0) (Space.unaryConst s 0) hp

theorem extra_mem (z : Fin (n+1) → ℝ) :
    z ∈ locus (n+1) (extra n P) ↔ drop z ∈ locus n P := by
  have e : onVector (n+1) (extra n P) z = onVector n P (drop z) := by
    rw [extra,applyAt,onVector,replaceVars_eval,onVector]
    congr 1
    funext i
    by_cases lt : i < n
    · have h : i+1 < n+1 := Nat.succ_lt_succ lt
      simp [slotTerm,lt,Term.eval,Formula.extend,Boundary.Syntax.slot,add_comm 1 i,h,drop]
    · simp [slotTerm,lt,Term.eval,Formula.extend]
  change onVector (n+1) (extra n P) z = 0 ↔ onVector n P (drop z) = 0
  rw [e]

theorem drop_up (x : Fin n → ℝ) (a : ℝ) : drop (up x a) = x := by
  ext i
  simp [drop,up]

theorem drop_cont : Continuous (drop (n:=n)) :=
  continuous_pi fun i => continuous_apply i.succ

theorem up_cont (x : Fin n → ℝ) : Continuous (up x) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero =>
    simpa [up,Function.comp_def] using Real.continuous_sqrt.comp
      ((continuous_id : Continuous (id : ℝ → ℝ)).sub (continuous_const (y:=penalty 0 x)))
  | succ j => simpa [up] using (continuous_const (y:=x j) : Continuous (fun _ : ℝ => x j))

theorem at_cont (a : ℝ) : Continuous (fun x : Fin n → ℝ => up x a) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero =>
    simpa [up,Function.comp_def] using Real.continuous_sqrt.comp
      ((continuous_const (y:=a)).sub (penalty_cont (ι:=Fin n) 0))
  | succ j => simpa [up] using (continuous_apply j : Continuous (fun x : Fin n → ℝ => x j))

theorem penalty_drop (z : Fin (n+1) → ℝ) :
    penalty 0 z = (z 0)^2 + penalty 0 (drop z) := by
  rw [penalty,Fin.sum_univ_succ]
  rfl

theorem up_mem (hx : x ∈ locus n P) (h : penalty 0 x ≤ a) :
    up x a ∈ fiber (locus (n+1) (extra n P)) (penalty 0) a := by
  constructor
  · rwa [extra_mem,drop_up]
  · rw [penalty_drop,drop_up]
    simp [up,Real.sq_sqrt (sub_nonneg.mpr h)]

theorem drop_mem {z : Fin (n+1) → ℝ}
    (hz : z ∈ fiber (locus (n+1) (extra n P)) (penalty 0) a) :
    drop z ∈ cut (locus n P) (penalty 0) a := by
  refine ⟨(extra_mem z).mp hz.1,?_⟩
  change penalty 0 (drop z) ≤ a
  rw [← hz.2,penalty_drop]
  exact le_add_of_nonneg_left (sq_nonneg _)

#print axioms extra_mem
#print axioms up_mem
end
end FiniteDrawing.FiniteZero.ContactRadius.Shell
