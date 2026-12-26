import SolverParamRelation
import SolverParamAccess
import SolverDependence

namespace Bridge.Workspace.Param
open Complexity Walk Rewrite
open Polar (cols order)
open Emit (ones)

def extent (k n D E : ℕ) := 2*k*(order n (D+1)*E)

theorem enough (k n D E : ℕ) :
    rows k n (extent k n D E + order n (D+1)*E) D <
    cols k (extent k n D E) (order n (D+1)) := by
  let M := extent k n D E
  let N := order n (D+1)
  have twice : (M+1+N*E)^k ≤ 2*(M+1)^k :=
    Polar.box_twice (Nat.succ_pos M) (Nat.le_succ M)
  change (M+N*E+1)^k * (D+1)^n < (M+1)^k * (N+1)
  rw [show M+N*E+1 = M+1+N*E by omega]
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _ twice) ?_
  rw [mul_comm 2, _root_.mul_assoc, mul_add, mul_one]
  exact Nat.lt_add_of_pos_right (pow_pos (Nat.succ_pos M) k)

theorem order_le {i n : ℕ} (hi : i < n) (D : ℕ) : D ≤ order n (D+1) := by
  have e := Nat.pow_le_pow_right (Nat.succ_pos D) (show 1 ≤ n by omega)
  rw [_root_.pow_one] at e
  change D+1 ≤ (D+1)^n at e
  unfold order
  omega

variable {X : Type} {s : X → Word} {k n D E L i : X → ℕ} {A : X → ℤ}
    {p e : X → Powers} {c : X → Coefs}

theorem construct (hk : Space s (fun x => ones (k x))) (hn : Space s (fun x => ones (n x)))
    (hD : Short s D) (hE : Short s E) (hL : Short s L)
    (hi : Short s i) (valid : ∀ x, i x < n x)
    (ha : ExactInt s A) (nz : ∀ x, A x ≠ 0)
    (hp : FastPowers s p) (he : FastPowers s e) (hc : Entries s c)
    (deg : ∀ x, Degree (k x) (n x) (D x) (E x) (L x) (p x) (e x)) :
    let M := fun x => extent (k x) (n x) (D x) (E x)
    let N := fun x => order (n x) (D x + 1)
    ∃ q, Entries s q ∧ ∀ x, (∃ u < (M x+1)^(k x), ∃ b ≤ N x, q x u b ≠ 0) ∧
      ∀ T z, Solves (k x) (n x) (D x) (L x) (p x) (e x) (c x) T z →
      ∀ y : ℝ, z (i x) = (A x : ℝ)*y → Polar.H (k x) (M x) (N x) (q x) 0 T y = 0 := by
  intro M N
  let B := fun x => M x + N x * E x
  have hN : Short s N := (Short.const s 2).mul (hD.succ.radixPow hn)
  have hM : Short s M := ((Short.const s 2).mul (Short.ofUnary hk)).mul (hN.mul hE)
  have hB : Short s B := hM.add (hN.mul hE)
  have hiRows : Short s (fun x => rows (k x) (n x) (B x) (N x)) :=
    (hB.succ.radixPow hk).mul (hN.succ.radixPow hn)
  have loRows : Short s (fun x => rows (k x) (n x) (B x) (D x)) :=
    (hB.succ.radixPow hk).mul (hD.succ.radixPow hn)
  have col : Short s (fun x => cols (k x) (M x) (N x)) :=
    (hM.succ.radixPow hk).mul hN.succ
  obtain ⟨m,hm,bd⟩ := hiRows.indexWidth
  have dn (x) : D x ≤ N x := order_le (valid x) _
  have entries : Entries s (fun x => matrix (k x) (n x) (B x) (D x) (M x) (N x)
      (L x) (m x) (i x) (p x) (e x) (c x)) := matrix_space hk hn hB hD hM hN hL hm hi hp he hc dn
    (fun x => Nat.le_add_right _ _)
  obtain ⟨f,hf,ok⟩ := entries.dependence loRows col (fun x => enough (k x) (n x) (D x) (E x))
  refine ⟨fun x => Polar.expand (N x) (A x) (f x),?_,fun x =>
    ⟨Polar.expand_ne (nz x) (ok x).1,fun _ _ hz _ hy =>
      relation (valid x) (dn x) le_rfl (bd x).le (deg x) hz hy (ok x).2⟩⟩
  intro Y u x j b ctx hj hb
  exact (hf x ctx ((hj.mul (hN.lift x ctx).succ).add hb)).mul ((ha.lift x ctx).pow hb)

#print axioms construct
end Bridge.Workspace.Param
