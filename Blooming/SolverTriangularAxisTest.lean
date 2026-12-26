import SolverTriangularAxisEntries
import SolverTriangularSign

namespace Bridge.Workspace.Triangular.LocalAxis
open Complexity FiniteDrawing.FiniteZero.Thom
open Bridge.Emit (ones)
open scoped Classical
noncomputable section

variable {X : Type} {s : X → Word} {k M N A b u : X → ℕ} {c : X → Polar.Table}
    {z : ∀ x, Fin (k x) → ℝ}

theorem entries_lift {Y : Type} {v : Y → Word} (hc : Walk.Entries s c) (x : Y → X)
    (ctx : Space v (fun y => s (x y))) : Walk.Entries v (fun y => c (x y)) := by
  intro Z t y a i hy ha hi
  exact hc (x ∘ y) (ctx.lift y hy) ha hi

theorem row_sign (hk : Space s (fun x => ones (k x))) (hM : Short s M)
    (hc : Walk.Entries s c) (hA : Short s A) (hz : VectorRead s z)
    (hb : Short s b) (hu : Short s u) :
    ExactInt s (fun x => signed (rows (M x) (c x) (A x) (z x) (b x) (u x))) := by
  let d x := k x*M x
  have hd : Short s d := (Short.ofUnary hk).mul hM
  let data x := entry (k x) (M x) (c x) (A x) (b x) (u x) (d x)
  have fast : IntFamily s data := by
    intro Y v x t ctx ht
    exact entry_space (c:=fun y => c (x y)) (hk.lift x ctx) (hM.lift x ctx)
      (entries_lift hc x ctx) (hA.lift x ctx) (hb.lift x ctx) (hu.lift x ctx) (hd.lift x ctx) ht
  exact Dense.grid_sign (F:=fun x v => rows (M x) (c x) (A x) v (b x) (u x))
    (A:=data) hk hd fast hz (fun _ => BoxCut.section_degree _ _ _ _ _ _ _)
    (fun _ _ => entry_eval _ _ _ _ _ _ _ _)

private theorem sameBit {a b : Prop} {ca : Decidable a} {cb : Decidable b} (h : a ↔ b) :
    @decide a ca = @decide b cb := by simp [h]

theorem live_space (hk : Space s (fun x => ones (k x))) (hM : Short s M)
    (hN : Short s N) (hc : Walk.Entries s c) (hA : Short s A) (hz : VectorRead s z) :
    Space s (fun x => [decide (Live (M x) (N x) (rows (M x) (c x) (A x) (z x)))]) := by
  let P x j l := rows (M x) (c x) (A x) (z x) j l ≠ 0
  have fast : Space s (fun x => [decide (∃ j < N x+1, ∃ l < M x+1, P x j l)]) := by
    refine (hN.succ.exists_lt (fun x j => ∃ l < M x+1, P x j l) ?_).change ?_
    rotate_left
    · intro x; simp only [List.cons.injEq,and_true,decide_eq_decide]
    intro Y v x j ctx hj
    refine ((hM.succ.lift x ctx).exists_lt (fun y l => P (x y) (j y) l) ?_).change ?_
    rotate_left
    · intro y; simp only [List.cons.injEq,and_true,decide_eq_decide]
    intro Z t y l hy hl
    have co := ctx.lift y hy
    have eq := row_sign (z:=fun a => z ((x ∘ y) a)) (c:=fun a => c ((x ∘ y) a)) (hk.lift (x ∘ y) co)
      (hM.lift (x ∘ y) co) (entries_lift hc (x ∘ y) co)
      (hA.lift (x ∘ y) co) (hz.lift (x ∘ y) co) (hj.lift y hy) hl
    apply (eq.eq_bit (ExactInt.const t 0)).notDecide.change
    intro a
    simp only [List.cons.injEq,and_true]
    apply sameBit
    exact not_congr (Rational.signed_zero _)
  apply fast.change
  intro x
  simp only [List.cons.injEq,and_true]
  apply sameBit
  simp only [Nat.lt_succ_iff,P,Live]

theorem top_space (hk : Space s (fun x => ones (k x))) (hM : Short s M)
    (hN : Short s N) (hc : Walk.Entries s c) (hz : VectorRead s z) :
    Short s (fun x => top (M x) (N x) (c x) (z x)) := by
  apply IntFamily.last (d:=fun x => indicator (M x) (N x) (c x) (z x)) _ hM
  intro Y v x a ctx ha
  have bit := live_space (z:=fun y => z (x y)) (c:=fun y => c (x y)) (hk.lift x ctx) (hM.lift x ctx)
    (hN.lift x ctx) (entries_lift hc x ctx) ha (hz.lift x ctx)
  apply (ExactInt.cond bit (ExactInt.const v 1) (ExactInt.const v 0)).change
  intro y
  simp [indicator]

#print axioms top_space
end
end Bridge.Workspace.Triangular.LocalAxis
