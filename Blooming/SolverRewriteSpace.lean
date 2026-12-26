import SolverRewrite
import SolverRadixSpace
import SolverWalkProduct
import SolverIntFamily

namespace Bridge.Workspace.Rewrite
open Complexity
open Emit (ones)

def FastPowers {X : Type} (s : X → Word) (e : X → Powers) : Prop :=
  ∀ {Y : Type} {u : Y → Word} (x : Y → X) {i t j : Y → ℕ},
    Space u (fun y => s (x y)) → Short u i → Short u t → Short u j →
    Short u (fun y => e (x y) (i y) (t y) (j y))

variable {X : Type} {s : X → Word} {k D B L u i j t a N : X → ℕ}
    {e : X → Powers} {c : X → Coefs}

theorem FastPowers.lift (he : FastPowers s e) {Y : Type} {v : Y → Word}
    (x : Y → X) (ctx : Space v (fun y => s (x y))) : FastPowers v (fun y => e (x y)) := by
  intro Z w y i t j hy hi ht hj
  exact he (x ∘ y) (ctx.lift y hy) hi ht hj

theorem digits_space (hB : Short s B) (hu : Short s u) (hj : Short s j) :
    Short s (fun x => digits (B x) (u x) (j x)) :=
  hB.succ.radixGet hu hj

theorem head_space (hk : Space s (fun x => ones (k x))) (hB : Short s B) (hu : Short s u) :
    Short s (fun x => head (k x) (B x) (u x)) :=
  hu.div (hB.succ.radixPow hk)

theorem addr_space {p : X → ℕ → ℕ} (hk : Space s (fun x => ones (k x)))
    (hB : Short s B) (ha : Short s a) (hp : Columns s p)
    (bd : ∀ x j, j < k x → p x j < B x + 1) :
    Short s (fun x => addr (k x) (B x) (a x) (p x)) :=
  (ha.mul (hB.succ.radixPow hk)).add (hB.succ.pack hk hp (fun _ => Nat.succ_pos _) bd)

theorem terminal_space (hk : Space s (fun x => ones (k x))) (hD : Short s D)
    (hB : Short s B) (ha : Short s a) (le : ∀ x, D x ≤ B x) :
    Short s (fun x => terminal (k x) (D x) (B x) (a x)) := by
  apply addr_space (p := fun x => digits (D x) (a x)) hk hB (head_space hk hD ha)
  · intro Y v x j ctx hj
    exact digits_space (hD.lift x ctx) (ha.lift x ctx) hj
  · intro x j _
    exact (Nat.mod_lt _ (Nat.succ_pos (D x))).trans_le (Nat.succ_le_succ (le x))

theorem unit_space (hi : Short s i) (ha : Short s a) (hj : Short s j) :
    Short s (fun x => unit (i x) (a x) (j x)) :=
  (Short.cond (hj.eq_bit hi) ha (Short.const s 0)).change fun _ => by simp [unit]

theorem seed_space (hk : Space s (fun x => ones (k x))) (hB : Short s B)
    (hN : Short s N) (hi : Short s i) (ha : Short s a) (le : ∀ x, N x ≤ B x) :
    Short s (fun x => seed (k x) (B x) (N x) (i x) (a x)) := by
  apply addr_space (p := fun x => unit (i x) (a x % (N x + 1))) hk hB (ha.div hN.succ)
  · intro Y v x j ctx hj
    exact unit_space (hi.lift x ctx) ((ha.rem hN.succ).lift x ctx) hj
  · intro x j _
    unfold unit
    split
    · exact (Nat.mod_lt _ (Nat.succ_pos _)).trans_le (Nat.succ_le_succ (le x))
    · exact Nat.succ_pos _

private theorem last_le (d : ℕ) (p : ℕ → ℕ) (j : ℕ) : last d p j ≤ j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [last]; split <;> omega

theorem pivot_space (hk : Space s (fun x => ones (k x))) (hD : Short s D)
    (hB : Short s B) (hu : Short s u) : Short s (fun x => pivot (k x) (D x) (B x) (u x)) := by
  apply (Short.ofUnary hk).fold (v := fun x => last (D x) (digits (B x) (u x)))
    (fun x j r => if D x < digits (B x) (u x) j then j+1 else r) (Short.const s 0)
  · intro Y v x j r ctx hj hr
    have w := digits_space (hB.lift x ctx) (hu.lift x ctx) hj
    exact (Short.cond ((hD.lift x ctx).lt_bit w) hj.succ hr).change fun _ => by simp
  · exact fun _ _ => rfl
  · exact fun _ _ h => (last_le _ _ _).trans (by omega)

theorem target_space (hk : Space s (fun x => ones (k x))) (hD : Short s D)
    (hB : Short s B) (he : FastPowers s e) (hu : Short s u) (ht : Short s t) :
    Short s (fun x => target (k x) (D x) (B x) (e x) (u x) (t x)) := by
  let r (x : X) := pivot (k x) (D x) (B x) (u x) - 1
  have hr : Short s r := (pivot_space hk hD hB hu).sub (Short.const s 1)
  let p (x : X) := nextExp (D x) (B x) (r x) (digits (B x) (u x)) (e x (r x) (t x))
  apply addr_space (p := p) hk hB (head_space hk hB hu).succ
  · intro Y v x j ctx hj
    have b := hB.lift x ctx
    have old := digits_space b (hu.lift x ctx) hj
    have cut := unit_space (hr.lift x ctx) (hD.succ.lift x ctx) hj
    have add := he x ctx (hr.lift x ctx) (ht.lift x ctx) hj
    exact ((old.sub cut).add add).rem b.succ
  · exact fun _ _ _ => Nat.mod_lt _ (Nat.succ_pos _)

theorem transfer_space (hk : Space s (fun x => ones (k x))) (hD : Short s D)
    (hB : Short s B) (hL : Short s L) (he : FastPowers s e) (hc : Walk.Entries s c) :
    Walk.Entries s (fun x => transfer (k x) (D x) (B x) (L x) (e x) (c x)) := by
  intro Y v x u w ctx hu hw
  let r (y : Y) := pivot (k (x y)) (D (x y)) (B (x y)) (u y)
  have hr : Short v r := pivot_space (hk.lift x ctx) (hD.lift x ctx) (hB.lift x ctx) hu
  let row (y : Y) (t : ℕ) :=
    if target (k (x y)) (D (x y)) (B (x y)) (e (x y)) (u y) t = w y
    then c (x y) (r y-1) t else 0
  have terms : IntFamily v row := by
    intro Z a y t hy ht
    have l := ctx.lift y hy
    have goal := target_space (e:=fun z => e (x (y z))) (hk.lift (x ∘ y) l) (hD.lift (x ∘ y) l)
      (hB.lift (x ∘ y) l) (he.lift (x ∘ y) l) (hu.lift y hy) ht
    have coeff := hc (x ∘ y) l ((hr.lift y hy).sub (Short.const a 1)) ht
    apply (ExactInt.cond (goal.eq_bit (hw.lift y hy)) coeff (ExactInt.const a 0)).change
    intro z
    simp [row]
  have fallback := Walk.identity_entry hu hw
  apply (ExactInt.cond hr.zero_bit fallback (terms.sum (hL.lift x ctx))).change
  intro y
  simp [transfer,r,Walk.identity,row]

#print axioms terminal_space
#print axioms seed_space
#print axioms pivot_space
#print axioms target_space
#print axioms transfer_space
end Bridge.Workspace.Rewrite
