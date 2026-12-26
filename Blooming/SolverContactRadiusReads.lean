import SolverContactRadiusReduction
import SolverVectorRead
import SolverPolarFormula
import SolverBandValid

namespace FiniteDrawing.FiniteZero.ContactRadius.Form
open Complexity Bridge.Workspace LeanCanny.ETR Set
open Bridge.Emit (ones)
open scoped Classical
noncomputable section

variable {X : Type} {s : X → Word} {n k : X → ℕ} {f q : X → Formula}
    {u : ∀ x, Nodes (n x) (f x) (k x)} {p : ∀ x, Links (n x) (f x) (k x)}

theorem point_read (hu : VectorRead (n:=fun x => vars (n x) (f x) (k x)) s u) :
    VectorRead (n:=n) s (fun x => point (n x) (f x) (k x) (u x)) := by
  intro Y t x i ctx hi
  let j (y : Y) : Fin (vars (n (x y)) (f (x y)) (k (x y))) :=
    ⟨(i y).val + 1,by
      have := (i y).isLt
      unfold vars Shell.Pair.len Shell.width dim
      omega⟩
  exact hu x j ctx hi.succ

theorem first_read (hp : VectorRead (n:=fun x => extraVars (n x) (f x) (k x)) s p) :
    VectorRead (n:=fun x => vars (n x) (f x) (k x)) s
      (fun x => Layout.fst (vars (n x) (f x) (k x)) (n x) (p x)) := by
  intro Y t x i ctx hi
  let j (y : Y) : Fin (extraVars (n (x y)) (f (x y)) (k (x y))) :=
    ⟨(i y).val,by
      have hi : (i y).val < vars (n (x y)) (f (x y)) (k (x y)) := (i y).isLt
      unfold extraVars Layout.dim
      omega⟩
  exact hp x j ctx hi

theorem second_read (r : Ready s n f k)
    (hp : VectorRead (n:=fun x => extraVars (n x) (f x) (k x)) s p) :
    VectorRead (n:=fun x => vars (n x) (f x) (k x)) s
      (fun x => Layout.snd (vars (n x) (f x) (k x)) (n x) (p x)) := by
  intro Y t x i ctx hi
  let j (y : Y) : Fin (extraVars (n (x y)) (f (x y)) (k (x y))) :=
    ⟨vars (n (x y)) (f (x y)) (k (x y)) + (i y).val,by
      have hi : (i y).val < vars (n (x y)) (f (x y)) (k (x y)) := (i y).isLt
      unfold extraVars Layout.dim
      omega⟩
  exact hp x j ctx ((Short.ofUnary (r.mainDim.lift x ctx)).add hi)

theorem holds_space {z : ∀ x, Fin (n x) → ℝ} (read : VectorRead s z)
    (hn : Space s (fun x => ones (n x))) (hf : Space s (fun x => (f x).toData.toBits)) :
    Space s (fun x => [decide ((f x).Holds (Formula.extend (z x)))]) := by
  obtain ⟨M,N,c,a,hm,hN,hc,ha,eq⟩ := read.realize hn
  apply (Polar.formula_space (k:=n) (c:=c) hn hm hN hc ha hf).change
  intro x
  have same : Polar.point (n x) (M x) (N x) (c x) (a x) = Formula.extend (z x) := by
    funext i
    by_cases h : i < n x
    · simpa [Formula.extend,h] using eq x ⟨i,h⟩
    · simp [Formula.extend,h,Polar.point_outside _ _ _ _ _ i (le_of_not_gt h)]
  simp only [same]

theorem live_space (hn : Space s (fun x => ones (n x)))
    (hf : Space s (fun x => (f x).toData.toBits))
    (hu : VectorRead (n:=fun x => vars (n x) (f x) (k x)) s u) :
    Space s (fun x => [decide (live (n x) (f x) (k x) (u x))]) := by
  have rd : VectorRead (n:=n) s (fun x => point (n x) (f x) (k x) (u x)) := by
    intro Y t x i ctx hi
    exact point_read (n:=n) (f:=f) (k:=k) (u:=u) hu x i ctx hi
  apply (holds_space (z:=fun x => point (n x) (f x) (k x) (u x)) rd hn hf).change
  intro x
  simp only [List.cons.injEq,and_true]
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  rfl

theorem check_space (hn : Space s (fun x => ones (n x)))
    (hf : Space s (fun x => (f x).toData.toBits))
    (hq : Space s (fun x => (q x).toData.toBits))
    (hu : VectorRead (n:=fun x => vars (n x) (f x) (k x)) s u) :
    Space s (fun x => [decide (check (n x) (f x) (q x) (k x) (u x))]) := by
  have a := live_space (k:=k) hn hf hu
  have rd : VectorRead (n:=n) s (fun x => point (n x) (f x) (k x) (u x)) := by
    intro Y t x i ctx hi
    exact point_read (n:=n) (f:=f) (k:=k) (u:=u) hu x i ctx hi
  have b := holds_space (z:=fun x => point (n x) (f x) (k x) (u x)) rd hn hq
  apply (a.andDecide b).change
  intro x
  simp only [List.cons.injEq,and_true]
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  rfl

#print axioms first_read
#print axioms second_read
#print axioms check_space
end
end FiniteDrawing.FiniteZero.ContactRadius.Form
