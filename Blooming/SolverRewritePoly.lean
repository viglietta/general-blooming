import SolverRewriteRep

namespace Bridge.Workspace.Rewrite
open Complexity Walk
open Emit (ones)

def box (k D : ℕ) := (D+1)^k

variable {X : Type} {s : X → Word} {k D L i : X → ℕ} {e : X → Powers} {c : X → Coefs}

theorem eliminant (hk : Space s (fun x => ones (k x)))
    (hD : Short s D) (hL : Short s L) (hi : Short s i) (lt : ∀ x, i x < k x)
    (he : FastPowers s e) (hc : Entries s c)
    (deg : ∀ x, ∀ j < k x, ∀ t < L x, weight (k x) (e x j t) ≤ D x) :
    ∃ f, IntFamily s f ∧ ∀ x, Eliminates (f x) (box (k x) (D x))
      {p | System (k x) (D x) (L x) (e x) (c x) p} (i x) := by
  let N := fun x => box (k x) (D x)
  let M := fun x => N x * N x
  let B := fun x => M x + N x
  have hn : Short s N := hD.succ.radixPow hk
  have hp : Short s M := hn.mul hn
  have hb : Short s B := hp.add hn
  obtain ⟨m,hm,sz⟩ := (hb.succ.mul (hb.succ.radixPow hk)).indexWidth
  have nb (x) : N x ≤ B x := Nat.le_add_left _ _
  have db (x) : D x ≤ B x := by
    have le : 1 ≤ k x := Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt (lt x))
    have e := Nat.pow_le_pow_right (Nat.succ_pos (D x)) le
    rw [Nat.pow_one] at e
    exact (Nat.le_succ _).trans (e.trans (nb x))
  let A := fun x => matrix (k x) (D x) (B x) (L x) (m x) (N x) (i x) (e x) (c x)
  have entry : Entries s A := matrix_space hk hm hD hb hL hn hi he hc db nb
  have dim (x) : (B x+1)*N x < (M x+1)*(N x+1) := by
    rw [show (M x+1)*(N x+1) = (B x+1)*N x+1 by unfold B M; ring]
    exact Nat.lt_succ_self _
  exact entry.eliminate (ι:=fun _ => ℕ)
    (R:=fun x => {p | System (k x) (D x) (L x) (e x) (c x) p})
    (hb.succ.mul hn) hp hn dim (fun _ _ h => h.1) i
    (fun x => represents _ _ _ _ _ _ _ _ _ _ (lt x) (db x) le_rfl (deg x) (sz x).le)

#print axioms eliminant
end Bridge.Workspace.Rewrite
