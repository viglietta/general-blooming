import SolverLift
import Mathlib.Topology.Algebra.GroupWithZero

namespace FiniteDrawing.Signs
open LeanCanny.ETR Set

variable {n : ℕ} (f : Formula) (x : Fin n → ℝ)
def stratum : Set (Fin n → ℝ) :=
  {y | ∀ p ∈ tests f, (value p x = 0 ↔ value p y = 0) ∧ (value p x < 0 ↔ value p y < 0)}

theorem lift_on : ContinuousOn (lift n f) (stratum f x) := by
  refine continuousOn_id.prodMk (continuousOn_pi.mpr ?_)
  intro i
  let p := (tests f).get i
  have e (y) (hy : y ∈ stratum f x) : value p x = 0 ↔ value p y = 0 :=
    (hy p (List.get_mem _ i)).1
  by_cases z : value p x = 0
  · apply (continuousOn_const (c:=(0:ℝ))).congr
    intro y hy
    exact congrArg Inv.inv ((e y hy).mp z) |>.trans inv_zero
  exact (continuous_value p).continuousOn.inv₀ (fun y hy h => z ((e y hy).mpr h))

theorem stratum_iff (h : f.arity ≤ n) (y : Fin n → ℝ) :
    JoinedIn (surface n f) (lift n f x) (lift n f y) ↔ JoinedIn (stratum f x) x y := by
  constructor
  · intro j
    have a := isPathConnected_pathComponentIn j.source_mem
    have b := (isPathConnected_iff.mp a).2 _ (mem_pathComponentIn_self j.source_mem) _ j
    apply (b.map continuous_fst.continuousOn).mono
    rintro _ ⟨z,hz,rfl⟩
    exact same_tests h hz
  · intro j
    apply (j.map (lift_on f x)).mono
    rintro _ ⟨z,_,rfl⟩
    exact lift_mem h _

theorem projected_path {s : Set (Fin n → ℝ)} (h : f.arity ≤ n)
    (sub : stratum f x ⊆ s) {y : Fin n → ℝ}
    (j : JoinedIn (surface n f) (lift n f x) (lift n f y)) : JoinedIn s x y :=
  ((stratum_iff f x h y).mp j).mono sub

theorem allowed (a : f.Holds (Formula.extend x)) :
    stratum f x ⊆ {y | f.Holds (Formula.extend y)} :=
  fun y hy => (test_congr f x y hy).mp a

#print axioms lift_on
#print axioms stratum_iff
end FiniteDrawing.Signs
