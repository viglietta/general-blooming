import SolverVectorAxes
import SolverVectorSlice

namespace Bridge.Workspace.Param
open Complexity LeanCanny.ETR FiniteDrawing.FiniteZero Thom Sweep
open SectionTerms (onVector locus)
open Emit (ones)
open scoped Classical
noncomputable section

variable {X : Type} {s : X → Word} {n M N : X → ℕ} {P h : X → Term}
    {g : ∀ x, Fin (n x) → Polar.Table} {l r v : X → ℝ}

theorem live_space {j : ∀ x, Tags (degrees (M x) (N x) (g x))}
    (u : ∀ x, Interval (P x) (h x) (M x) (N x) (g x) (l x) (r x) (v x))
    (V : LevelCode s v) (hM : Short s M) (hN : Short s N) (hg : AxisAccess s g)
    (hn : Space s (fun x => ones (n x))) (hp : Space s (fun x => (P x).toData.toBits))
    (hh : Space s (fun x => (h x).toData.toBits)) (hj : TagAccess s j) :
    Space s (fun x => [decide (Live (P x) (h x) (M x) (N x) (g x) (v x) (j x))]) := by
  let ok x := AllValid (M x) (N x) (g x) (v x) (j x)
  let z x := route (M x) (g x) (degrees (M x) (N x) (g x)) (j x) (v x)
  have test : Space s (fun x => [decide (ok x)]) := by
    apply (Short.all_Fin (Short.ofUnary hn)
      (fun x i => AxisLabel.Valid (M x) (degrees (M x) (N x) (g x) i) (g x i) (v x) (j x i).val)
      (fun x i ctx hi => (valid_axis u V hM hN hg hj x i ctx hi).1)).change
    intro x
    simp only [List.cons.injEq,and_true]
    rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    exact Iff.rfl
  have read : VectorRead (fun y : Subtype ok => s y.val) (n:=fun y => n y.val)
      (fun y => z y.val) := by
    intro Y t x i ctx hi
    exact (valid_axis u V hM hN hg hj (fun y => (x y).val) i ctx hi).2
      (fun y => (x y).property (i y))
  have bit := read.slice (V.lift Subtype.val (Space.id _))
    (hn.pull Subtype.val) (hp.pull Subtype.val) (hh.pull Subtype.val)
  apply (Space.whenTrue (p:=ok) test bit).change
  intro x
  rw [live_iff]
  by_cases yes : ok x
  · have good : AllValid (M x) (N x) (g x) (v x) (j x) := yes
    simp [ok,good,z]
  · have no : ¬AllValid (M x) (N x) (g x) (v x) (j x) := yes
    simp [ok,no]

theorem used_space {j : ∀ x, Fin (tagBound (n x) (N x))}
    (u : ∀ x, Interval (P x) (h x) (M x) (N x) (g x) (l x) (r x) (v x))
    (V : LevelCode s v) (hM : Short s M) (hN : Short s N) (hg : AxisAccess s g)
    (hn : Space s (fun x => ones (n x))) (hp : Space s (fun x => (P x).toData.toBits))
    (hh : Space s (fun x => (h x).toData.toBits)) (hj : Short s (fun x => (j x).val)) :
    Space s (fun x => [decide (j x ∈ usedTags (P x) (h x) (M x) (N x) (g x) (v x))]) := by
  have yes := live_space (j:=fun x => unpackTag (M x) (N x) (g x) (j x).val)
    u V hM hN hg hn hp hh (tag_access hM hN hg hj)
  apply (yes.andDecide (canonical_bit hn hM hN hg hj)).change
  intro x
  simp only [List.cons.injEq,and_true]
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  exact and_congr_right fun _ => Fin.ext_iff.symm

#print axioms live_space
#print axioms used_space
end
end Bridge.Workspace.Param
