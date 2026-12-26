import SolverRewriteSpace
import SolverEffective

namespace Bridge.Workspace.Rewrite
open Complexity Walk
open Emit (ones)

def matrix (k D B L m N i : ℕ) (e : Powers) (c : Coefs) (row col : ℕ) :=
  Walk.pow m (transfer k D B L e c) (B+1) (seed k B N i col % 2^m)
    (terminal k D B row % 2^m)

variable {X : Type} {s : X → Word} {k D B L m N i : X → ℕ} {e : X → Powers} {c : X → Coefs}

theorem matrix_space (hk : Space s (fun x => ones (k x)))
    (hm : Space s (fun x => ones (m x))) (hD : Short s D)
    (hB : Short s B) (hL : Short s L) (hN : Short s N) (hi : Short s i)
    (he : FastPowers s e) (hc : Entries s c) (le : ∀ x, D x ≤ B x) (ln : ∀ x, N x ≤ B x) :
    Entries s (fun x => matrix (k x) (D x) (B x) (L x) (m x) (N x) (i x) (e x) (c x)) := by
  let T := fun x => transfer (k x) (D x) (B x) (L x) (e x) (c x)
  have h : Entries s T := transfer_space hk hD hB hL he hc
  intro Y u x row col hx a b
  have p : Entries u (fun y => T (x y)) := by
    intro Z v y l j hy hl hj
    exact h (x ∘ y) (hx.lift y hy) hl hj
  have d := hk.lift x hx
  have w := hm.lift x hx
  have t := hB.lift x hx
  have left := seed_space d t (hN.lift x hx) (hi.lift x hx) b (fun y => ln (x y))
  have right := terminal_space d (hD.lift x hx) t a (fun y => le (x y))
  exact p.power w t.succ (left.rem (Short.two_pow w)) (right.rem (Short.two_pow w))
    (fun _ => Nat.mod_lt _ (Nat.two_pow_pos _)) (fun _ => Nat.mod_lt _ (Nat.two_pow_pos _))

#print axioms matrix_space
end Bridge.Workspace.Rewrite
