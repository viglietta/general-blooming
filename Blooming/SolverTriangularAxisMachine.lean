import SolverTriangularBoundary
import SolverAxisFamily

namespace Bridge.Workspace.Triangular.LocalAxis
open Complexity Rewrite FiniteDrawing.FiniteZero LeanCanny.ETR
open Bridge.Emit (ones)
open Symbolic (measurements measurement_access data data_live data_law)
noncomputable section

variable {X : Type} {s : X → Word} {k n D E L : X → ℕ}
    {p e : X → Powers} {c : X → Coefs} {A : X → ℤ}

theorem construct_all (hk : Space s (fun x => ones (k x))) (hn : Space s (fun x => ones (n x)))
    (hD : Short s D) (hE : Short s E) (hL : Short s L)
    (ha : ExactInt s A) (nz : ∀ x, A x ≠ 0)
    (hp : FastPowers s p) (he : FastPowers s e) (hc : Walk.Entries s c)
    (deg : ∀ x, Param.Degree (k x) (n x) (D x) (E x) (L x) (p x) (e x)) :
    ∃ M R, Short s M ∧ Short s R ∧ ∃ q : ∀ x, Fin (n x) → Polar.Table,
      Param.AxisAccess s q ∧ ∀ x i,
      (∀ T, Polar.row (k x) (M x) (q x i) T (R x) ≠ 0) ∧
      ∀ T z, Param.Solves (k x) (n x) (D x) (L x) (p x) (e x) (c x) T z →
      ∀ y : ℝ, z i.val = (A x : ℝ)*y → Polar.H (k x) (M x) (R x) (q x i) 0 T y = 0 := by
  let N := fun x => n x * D x + (D x + 1)
  let B := fun x => N x * E x
  have hN : Short s N := ((Short.ofUnary hn).mul hD).add hD.succ
  have hB : Short s B := hN.mul hE
  have le (x) : D x + 1 ≤ N x := Nat.le_add_left _ _
  have sum (x) : n x * D x + 1 ≤ N x := Nat.add_le_add_left (Nat.succ_pos _) _
  obtain ⟨r,hr,pad⟩ := (hD.succ.radixPow hn).indexWidth
  obtain ⟨m,hm,size⟩ := ((hB.succ.radixPow hk).mul (hN.succ.radixPow hn)).indexWidth
  let M := fun x => 2^r x * (k x * B x)
  have hM : Short s M := (Short.two_pow hr).mul ((Short.ofUnary hk).mul hB)
  obtain ⟨w,hw,mom⟩ := Grid.family hM
  let V (x : X) (i : Fin (n x)) := measurements (k x) (n x) (B x) (D x) (N x) (L x)
    (m x) i.val (r x) (M x) (p x) (e x) (c x) (A x)
  let q (x : X) (i : Fin (n x)) := data (k x) (n x) (B x) (D x) (N x) (L x) (m x)
    i.val (r x) (M x) (p x) (e x) (c x) (A x) (w x)
  have hq : Param.AxisAccess s q := by
    intro Y u x i ctx hi
    have co : Walk.Entries u (fun y => c (x y)) := by
      intro Z t y a b hy h₁ h₂
      exact hc (x ∘ y) (ctx.lift y hy) h₁ h₂
    have wa : Walk.Entries u (fun y => w (x y)) := by
      intro Z t y a b hy h₁ h₂
      exact hw (x ∘ y) (ctx.lift y hy) h₁ h₂
    have samples : Walk.Entries u (fun y => V (x y) (i y)) :=
      measurement_access (p:=fun y => p (x y)) (e:=fun y => e (x y)) (c:=fun y => c (x y))
        (hk.lift x ctx) (hn.lift x ctx) (hB.lift x ctx) (hD.lift x ctx)
        (hN.lift x ctx) (hL.lift x ctx) (hm.lift x ctx) hi (hr.lift x ctx)
        (hM.lift x ctx) (hp.lift x ctx) (he.lift x ctx) co (ha.lift x ctx) (fun y => le (x y))
    intro Z t y a b hy h₁ h₂
    exact Grid.extract_space (w:=fun y => w (x y)) (f:=fun y => V (x y) (i y))
      (hk.lift x ctx) (hM.lift x ctx) wa samples y hy h₂ h₁
  refine ⟨M,_,hM,Short.two_pow hr,q,hq,fun x i => ⟨?_,?_⟩⟩
  · exact data_live (k:=k x) (B:=B x) (r:=r x) (mom x) le_rfl
      (n x) (D x) (N x) (L x) (m x) i.val (p x) (e x) (c x) (nz x)
  · intro T z sol y eq
    exact data_law (k:=k x) (B:=B x) (r:=r x) (m:=m x) (mom x) le_rfl
      i.isLt (le x) (sum x) le_rfl (size x).le (pad x).le (deg x) sol eq

#print axioms construct_all
end
end Bridge.Workspace.Triangular.LocalAxis
