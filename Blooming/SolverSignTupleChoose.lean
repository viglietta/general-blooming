import SolverSignTuple
import SolverTensorLift

namespace Bridge.Workspace.Polar
open Complexity FiniteDrawing.FiniteZero.Thom
open Emit (ones)
noncomputable section
open scoped Classical

variable {X : Type} {s : X → Word} {k M N D : X → ℕ}
    {c : X → Table} {P : ∀ x, Fin (k x) → Poly}
    {d j : ∀ x, Fin (k x) → ℕ} {z : X → ℕ → ℝ}

theorem choose_tuple (hk : Space s (fun x => ones (k x))) (hm : Short s M)
    (hn : Short s N) (hc : Walk.Entries s c)
    (valid : ∀ x, Valid (k x) (M x) (N x) (c x) (Roots (P x)))
    (hp : Companion.Family s P) (hd : AxisValues s d)
    (dp : ∀ x i, natDegree (P x i) ≤ d x i) (nz : ∀ x i, P x i ≠ 0)
    (hj : AxisValues s j) (ok : ∀ x i, HasLabel (d x i) (P x i) (j x i) (z x i.val)) :
    ∃ a, Short s a ∧ ∀ x, a x < count (k x) (M x) (N x) ∧
      ∀ i < k x, point (k x) (M x) (N x) (c x) (a x) i = z x i := by
  let size x := count (k x) (M x) (N x)
  let check (x : X) (a : ℕ) := ∀ i : Fin (k x), HasLabel (d x i) (P x i) (j x i)
    (point (k x) (M x) (N x) (c x) a i.val)
  let score (x : X) (a : ℕ) : ℤ := if check x a then 1 else 0
  have fast : IntFamily s score := by
    intro Y t x a ctx ha
    have tables : Walk.Entries t (fun y => c (x y)) := by
      intro Z u y i r e hi hr
      exact hc (x ∘ y) (ctx.lift y e) hi hr
    have family : Companion.Family t (fun y => P (x y)) := by
      intro Z u y i e hi
      exact hp (x ∘ y) (ctx.lift y e) hi
    have deg : AxisValues t (fun y => d (x y)) := by
      intro Z u y i e hi
      exact hd (x ∘ y) i (ctx.lift y e) hi
    have labels : AxisValues t (fun y => j (x y)) := by
      intro Z u y i e hi
      exact hj (x ∘ y) i (ctx.lift y e) hi
    have read := point_matches (k:=k ∘ x) (P:=fun y => P (x y)) (c:=c ∘ x)
      (hk.lift x ctx) (hm.lift x ctx) (hn.lift x ctx) tables ha family deg
      (fun y => dp (x y)) (fun y => nz (x y)) labels
    apply (ExactInt.cond read (ExactInt.const t 1) (ExactInt.const t 0)).change
    intro y
    simp only [score,check,decide_eq_true_eq,Function.comp_apply]
  refine ⟨fun x => lastNZ (score x) (size x-1),
    IntFamily.last (d:=score) fast ((count_space hk hm hn).sub (Short.const s 1)),?_⟩
  intro x
  have root : Roots (P x) (z x) := fun i => (ok x i).1
  obtain ⟨a,ha,eq⟩ := covers _ _ _ _ (z x) (valid x).1 ((valid x).2 _ root)
  change a < size x at ha
  have success : check x a := by
    intro i
    rw [eq i i.isLt]
    exact ok x i
  have hit : score x a ≠ 0 := by simp [score,success]
  have chosen : check x (lastNZ (score x) (size x-1)) := by
    have yes := lastNZ_exists (score x) (size x-1) ⟨a,by omega,hit⟩
    by_contra bad
    exact yes (ite_eq_right bad)
  refine ⟨(lastNZ_le _ _).trans_lt (show size x-1 < size x by omega),?_⟩
  intro i hi
  have iff := hasLabel_iff (i:=j x ⟨i,hi⟩) (dp x ⟨i,hi⟩) (nz x ⟨i,hi⟩)
  exact ((iff _).mp (chosen ⟨i,hi⟩)).2.trans ((iff _).mp (ok x ⟨i,hi⟩)).2.symm

theorem realize_tuple (hk : Space s (fun x => ones (k x))) (hD : Short s D)
    (hp : Companion.Family s P) (hd : AxisValues s d)
    (dp : ∀ x i, natDegree (P x i) ≤ d x i) (nz : ∀ x i, P x i ≠ 0)
    (bound : ∀ x i, natDegree (P x i) ≤ D x)
    (hj : AxisValues s j) (ok : ∀ x i, HasLabel (d x i) (P x i) (j x i) (z x i.val)) :
    ∃ M N c a, Short s M ∧ Short s N ∧ Walk.Entries s c ∧ Short s a ∧
      ∀ x i, i < k x → point (k x) (M x) (N x) (c x) (a x) i = z x i := by
  obtain ⟨c,hc,e⟩ := common (P:=P) hk hD.succ (fun _ => Nat.succ_pos _) hp
    (fun x i => Nat.le_succ_of_le (bound x i)) nz
  have hn : Short s (fun x => order (k x) (D x+1)) :=
    (Short.const s 2).mul (hD.succ.radixPow hk)
  have hm : Short s (fun x => extent (k x) (D x+1)) :=
    ((Short.const s 2).mul (Short.ofUnary hk)).mul hn
  obtain ⟨a,ha,eq⟩ := choose_tuple (P:=P) (c:=c) (z:=z) hk hm hn hc e hp hd dp nz hj ok
  exact ⟨_,_,c,a,hm,hn,hc,ha,fun x => (eq x).2⟩

#print axioms choose_tuple
#print axioms realize_tuple
end
end Bridge.Workspace.Polar
