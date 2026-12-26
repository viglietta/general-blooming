import SolverAddressSearch

namespace Bridge.Workspace
open Complexity FiniteDrawing.FiniteZero Thom Sweep Set
open Emit (ones)
open scoped Classical
noncomputable section

variable {X : Type} {s : X → Word} {n : X → ℕ}

theorem VectorRead.same {a b : ∀ x, Fin (n x) → ℝ} (hn : Short s n)
    (ha : VectorRead s a) (hb : VectorRead s b) :
    Space s (fun x => [decide (a x = b x)]) := by
  have all := Short.all_Fin hn (fun x i => a x i = b x i) (by
    intro Y u x i ctx hi
    obtain ⟨A⟩ := ha x i ctx hi
    obtain ⟨B⟩ := hb x i ctx hi
    exact A.eq B)
  apply all.change
  intro x
  simp only [List.cons.injEq,and_true]
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  exact ⟨fun e => funext e,fun e => congrFun e⟩

namespace Param.Address
variable {r : X → Query}

private theorem one_point {m : ℕ} {S : Set (Fin m → ℝ)} (small : S.Finite)
    {a b : Fin m → ℝ} (ha : a ∈ S) :
    b ∈ connectedComponentIn S a ↔ a = b := by
  refine ⟨fun h => ?_,fun e => by rw [← e]; exact mem_connectedComponentIn ha⟩
  let C := connectedComponentIn S a
  have conn : IsPreconnected C := isPreconnected_connectedComponentIn
  have left : a ∈ C := mem_connectedComponentIn ha
  funext i
  have no (x y : Fin m → ℝ) (hx : x ∈ C) (hy : y ∈ C) (lt : x i < y i) : False := by
    apply Ioo_infinite lt
    apply (small.image (fun z => z i)).subset
    intro u hu
    obtain ⟨z,hz,eq⟩ := conn.intermediate_value hx hy (continuous_apply i).continuousOn
      (show u ∈ Icc (x i) (y i) from ⟨hu.1.le,hu.2.le⟩)
    exact ⟨z,connectedComponentIn_subset _ _ hz,eq⟩
  exact le_antisymm (le_of_not_gt (no b a h left)) (le_of_not_gt (no a b left h))

theorem finite_test (hn : Space s (fun x => ones (r x).n))
    (fin : ∀ x t, (sliceSet (r x) t).Finite) : CutTest s r := by
  intro Y u x a z w ctx _ hz hw mem _
  apply (VectorRead.same (Short.ofUnary (hn.lift x ctx)) hz hw).change
  intro y
  simp only [List.cons.injEq,and_true]
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,one_point (fin (x y) (a y)) (mem y)]

#print axioms VectorRead.same
#print axioms finite_test
end Param.Address
end
end Bridge.Workspace
