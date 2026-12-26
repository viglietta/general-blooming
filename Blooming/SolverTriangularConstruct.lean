import SolverTriangularData
import SolverTriangularRead
import SolverGridSpace
import SolverWeightFamily

namespace Bridge.Workspace.Triangular.Symbolic
open Complexity Rewrite Finset
open Bridge.Emit (ones)

variable {X : Type} {s : X → Word} {k n B D N E L m i r M : X → ℕ}
    {p e : X → Powers} {w c : X → Coefs} {A : X → ℤ}

theorem measurement_access (hk : Space s (fun x => ones (k x))) (hn : Space s (fun x => ones (n x)))
    (hB : Short s B) (hD : Short s D) (hN : Short s N) (hL : Short s L)
    (hm : Space s (fun x => ones (m x))) (hi : Short s i) (hr : Space s (fun x => ones (r x)))
    (hM : Short s M) (hp : FastPowers s p) (he : FastPowers s e) (hc : Walk.Entries s c)
    (ha : ExactInt s A) (le : ∀ x, D x + 1 ≤ N x) :
    Walk.Entries s (fun x => measurements (k x) (n x) (B x) (D x) (N x) (L x) (m x)
      (i x) (r x) (M x) (p x) (e x) (c x) (A x)) := by
  intro Y u x j g hx hj hg
  have co : Walk.Entries u (fun y => c (x y)) := by
    intro Z v y a b hy hab hb
    exact hc (x ∘ y) (hx.lift y hy) hab hb
  let P := fun y => intMat (k (x y)) (n (x y)) (B (x y)) (D (x y)) (N (x y)) (L (x y))
    (m (x y)) (i (x y)) (p (x y)) (e (x y)) (c (x y)) (digits (M (x y)) (g y))
  have matrix : Walk.Entries u P :=
    intMat_access (p:=fun y => p (x y)) (e:=fun y => e (x y)) (c:=fun y => c (x y))
      (hk.lift x hx) (hn.lift x hx) (hB.lift x hx) (hD.lift x hx) (hN.lift x hx)
      (hL.lift x hx) (hm.lift x hx) (hi.lift x hx) (hp.lift x hx) (he.lift x hx) co
      (hM.lift x hx) hg (fun y => le (x y))
  have width := hr.lift x hx
  have entry : IntFamily u (fun y => Walk.characteristic (r (x y)) (P y)) := matrix.char width
  exact (entry.get ((Short.two_pow width).sub hj)).mul ((ha.lift x hx).pow hj)

theorem construct (hk : Space s (fun x => ones (k x))) (hn : Space s (fun x => ones (n x)))
    (hD : Short s D) (hE : Short s E) (hL : Short s L)
    (hi : Short s i) (valid : ∀ x, i x < n x)
    (ha : ExactInt s A) (nz : ∀ x, A x ≠ 0)
    (hp : FastPowers s p) (he : FastPowers s e) (hc : Walk.Entries s c)
    (deg : ∀ x, Param.Degree (k x) (n x) (D x) (E x) (L x) (p x) (e x)) :
    ∃ M R q, Short s M ∧ Short s R ∧ Walk.Entries s q ∧ ∀ x,
      (∀ T, Polar.row (k x) (M x) (q x) T (R x) ≠ 0) ∧
      ∀ T z, Param.Solves (k x) (n x) (D x) (L x) (p x) (e x) (c x) T z →
      ∀ y : ℝ, z (i x) = (A x : ℝ)*y → Polar.H (k x) (M x) (R x) (q x) 0 T y = 0 := by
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
  let V := fun x => measurements (k x) (n x) (B x) (D x) (N x) (L x) (m x)
    (i x) (r x) (M x) (p x) (e x) (c x) (A x)
  have samples : Walk.Entries s V :=
    measurement_access (p:=p) (e:=e) (c:=c) hk hn hB hD hN hL hm hi hr hM hp he hc ha le
  let q := fun x => data (k x) (n x) (B x) (D x) (N x) (L x) (m x)
    (i x) (r x) (M x) (p x) (e x) (c x) (A x) (w x)
  have hq : Walk.Entries s q := by
    intro Y u x a b hx ha hb
    exact Grid.extract_space (w:=w) (f:=V) hk hM hw samples x hx hb ha
  refine ⟨M,_,q,hM,Short.two_pow hr,hq,fun x => ⟨?_,?_⟩⟩
  · exact data_live (k:=k x) (B:=B x) (r:=r x) (mom x) le_rfl
      (n x) (D x) (N x) (L x) (m x) (i x) (p x) (e x) (c x) (nz x)
  · intro T z sol y eq
    exact data_law (k:=k x) (B:=B x) (r:=r x) (m:=m x) (mom x) le_rfl
      (valid x) (le x) (sum x) le_rfl (size x).le (pad x).le (deg x) sol eq

#print axioms construct
end Bridge.Workspace.Triangular.Symbolic
