import SolverSigns
import SolverEquation
import SolverSignPath

namespace FiniteDrawing.Signs
open LeanCanny.ETR Set

variable (n : ℕ) (f : Formula)
abbrev Lifted := (Fin n → ℝ) × (Fin (tests f).length → ℝ)
noncomputable def lift (x : Fin n → ℝ) : Lifted n f :=
  (x, fun i => (value ((tests f).get i) x)⁻¹)
noncomputable def env (z : Lifted n f) (j : ℕ) :=
  if h : j < n then z.1 ⟨j,h⟩ else Formula.extend z.2 (j-n)

theorem env_left (z : Lifted n f) {i : ℕ} (h : i < n) :
    env n f z i = Formula.extend z.1 i := by simp [env,Formula.extend,h]
theorem env_right (z : Lifted n f) (i : Fin (tests f).length) :
    env n f z (n+i.val) = z.2 i := by simp [env,Formula.extend]
theorem env_cont (j : ℕ) : Continuous (fun z => env n f z j) := by
  unfold env Formula.extend
  split
  · exact (continuous_apply _).comp continuous_fst
  split
  · exact (continuous_apply _).comp continuous_snd
  exact continuous_const

def surface : Set (Lifted n f) := {z | (equation n (tests f)).eval (env n f z) = 0}

theorem closed : IsClosed (surface n f) := by
  have c (p : Term) : Continuous (fun z => p.eval (env n f z)) := by
    induction p with
    | const => exact continuous_const
    | var j => exact env_cont n f j
    | add _ _ a b => exact a.add b
    | mul _ _ a b => exact a.mul b
  exact isClosed_eq (c _) continuous_const

variable {n f}
theorem mem_iff (h : Formula.arity f ≤ n) (z : Lifted n f) :
    z ∈ surface n f ↔ ∀ i, z.2 i = (value ((tests f).get i) z.1)⁻¹ := by
  rw [surface,mem_ofPred_eq,equation_ok]
  apply forall_congr'
  intro i
  rw [env_right]
  have e : ((tests f).get i).arity ≤ n := (arity_of_mem (List.get_mem _ i)).trans h
  rw [Term.eval_congr ((tests f).get i) (env n f z) (Formula.extend z.1)
    (fun j a => env_left n f z (a.trans_le e))]
  rfl

theorem lift_mem (h : Formula.arity f ≤ n) (x : Fin n → ℝ) : lift n f x ∈ surface n f :=
  (mem_iff h _).mpr fun _ => rfl
theorem unique (h : Formula.arity f ≤ n) {z : Lifted n f} (a : z ∈ surface n f) :
    lift n f z.1 = z := Prod.ext rfl (funext fun i => ((mem_iff h z).mp a i).symm)
theorem same_tests (h : Formula.arity f ≤ n) {z y : Lifted n f} (a : JoinedIn (surface n f) z y) :
    ∀ p ∈ tests f, (value p z.1 = 0 ↔ value p y.1 = 0) ∧
      (value p z.1 < 0 ↔ value p y.1 < 0) := by
  intro p hp
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
  exact same_sign (S:=surface n f) (x:=z) (y:=y)
    (p:=fun v => value ((tests f).get i) v.1) (u:=fun v => v.2 i)
    ((continuous_value _).comp continuous_fst) ((continuous_apply i).comp continuous_snd)
    (fun v hv => (mem_iff h v).mp hv i) a

theorem truth (h : Formula.arity f ≤ n) {z y : Lifted n f} (a : JoinedIn (surface n f) z y) :
    f.Holds (Formula.extend z.1) ↔ f.Holds (Formula.extend y.1) :=
  test_congr _ _ _ (same_tests h a)

#print axioms closed
#print axioms lift_mem
#print axioms unique
#print axioms truth
end FiniteDrawing.Signs
