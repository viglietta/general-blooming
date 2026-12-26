import SolverTriangularSymbolic
import SolverParamAccess

namespace Bridge.Workspace.Triangular.Symbolic
open Complexity Rewrite Finset
open Bridge.Emit (ones)

variable {X : Type} {s : X → Word} {k n B D N L m i u v a r M : X → ℕ}
    {p e : X → Powers} {c : X → Coefs}

theorem addr_access (hk : Space s (fun x => ones (k x))) (hn : Space s (fun x => ones (n x)))
    (hB : Short s B) (hD : Short s D) (hN : Short s N) (hi : Short s i)
    (hu : Short s u) (le : ∀ x, D x + 1 ≤ N x) :
    Short s (fun x => addrOf (k x) (n x) (B x) (D x) (N x) (i x) (u x)) := by
  apply Param.loc_space (a:=fun _ _ => 0) (b:=fun x => multExp (D x) (i x) (u x))
    hk hn hB hN
  · intro Y t _ j _ _
    exact Short.const t 0
  · intro Y t x j ctx hj
    exact (digits_space (hD.lift x ctx) (hu.lift x ctx) hj).add
      (unit_space (hi.lift x ctx) (Short.const t 1) hj)
  · exact fun _ _ _ => Nat.succ_pos _
  · exact fun x _ _ => Nat.lt_succ_of_le ((entry_degree _ _ _ _).trans (le x))

theorem raw_access (hk : Space s (fun x => ones (k x))) (hn : Space s (fun x => ones (n x)))
    (hB : Short s B) (hD : Short s D) (hN : Short s N) (hL : Short s L)
    (hm : Space s (fun x => ones (m x))) (hi : Short s i)
    (hp : FastPowers s p) (he : FastPowers s e) (hc : Walk.Entries s c)
    (hu : Short s u) (hv : Short s v) (ha : Short s a) (le : ∀ x, D x + 1 ≤ N x) :
    ExactInt s (fun x => raw (k x) (n x) (B x) (D x) (N x) (L x) (m x) (i x)
      (p x) (e x) (c x) (u x) (v x) (a x)) := by
  let A := fun x => Param.step (k x) (n x) (B x) (D x) (N x) (L x) (p x) (e x) (c x)
  have step : Walk.Entries s A := Param.step_space hk hn hB hD hN hL hp he hc
  have left := addr_access hk hn hB hD hN hi hu le
  have right := terminal_space hn hD hN ((ha.mul (hD.succ.radixPow hn)).add hv)
    (fun x => Nat.le_of_succ_le (le x))
  exact step.power hm hN.succ (left.rem (Short.two_pow hm)) (right.rem (Short.two_pow hm))
    (fun _ => Nat.mod_lt _ (Nat.two_pow_pos _)) (fun _ => Nat.mod_lt _ (Nat.two_pow_pos _))

theorem intMat_access {g : X → ℕ}
    (hk : Space s (fun x => ones (k x))) (hn : Space s (fun x => ones (n x)))
    (hB : Short s B) (hD : Short s D) (hN : Short s N) (hL : Short s L)
    (hm : Space s (fun x => ones (m x))) (hi : Short s i)
    (hp : FastPowers s p) (he : FastPowers s e) (hc : Walk.Entries s c)
    (hM : Short s M) (hg : Short s g) (le : ∀ x, D x + 1 ≤ N x) :
    Walk.Entries s (fun x => intMat (k x) (n x) (B x) (D x) (N x) (L x) (m x) (i x)
      (p x) (e x) (c x) (digits (M x) (g x))) := by
  intro Y v x u j ctx hu hj
  let F (y : Y) (a : ℕ) :=
    raw (k (x y)) (n (x y)) (B (x y)) (D (x y)) (N (x y)) (L (x y)) (m (x y)) (i (x y))
      (p (x y)) (e (x y)) (c (x y)) (u y) (j y) a *
      ∏ l ∈ range (k (x y)), (digits (M (x y)) (g (x y)) l : ℤ) ^ digits (B (x y)) a l
  have f : IntFamily v F := by
    intro Z w y a hy ha
    have hz := ctx.lift y hy
    have b : Walk.Entries w (fun z => c (x (y z))) := by
      intro V t z r q hq hr ht
      exact hc ((x ∘ y) ∘ z) (hz.lift z hq) hr ht
    have entry := raw_access (p:=fun z => p (x (y z))) (e:=fun z => e (x (y z)))
      (c:=fun z => c (x (y z))) (hk.lift (x ∘ y) hz) (hn.lift (x ∘ y) hz)
      (hB.lift (x ∘ y) hz) (hD.lift (x ∘ y) hz) (hN.lift (x ∘ y) hz) (hL.lift (x ∘ y) hz)
      (hm.lift (x ∘ y) hz) (hi.lift (x ∘ y) hz) (hp.lift (x ∘ y) hz)
      (he.lift (x ∘ y) hz) b (hu.lift y hy) (hj.lift y hy) ha (fun z => le (x (y z)))
    have col : IntFamily w (fun z l => (digits (M (x (y z))) (g (x (y z))) l : ℤ) ^
        digits (B (x (y z))) (a z) l) := by
      intro V t z l hq hl
      have sub := hz.lift z hq
      have base := digits_space (hM.lift ((x ∘ y) ∘ z) sub) (hg.lift ((x ∘ y) ∘ z) sub) hl
      exact base.exactInt.pow (digits_space (hB.lift ((x ∘ y) ∘ z) sub) (ha.lift z hq) hl)
    exact entry.mul (col.prod ((Short.ofUnary hk).lift (x ∘ y) hz))
  have a := f.sum ((hB.succ.radixPow hk).lift x ctx)
  apply (ExactInt.cond (hu.lt_bit ((hD.succ.radixPow hn).lift x ctx)) a (ExactInt.const v 0)).change
  intro y
  simp [F,intMat]

#print axioms intMat_access
end Bridge.Workspace.Triangular.Symbolic
