import SolverParam
import SolverRewriteSpace

namespace Bridge.Workspace.Param
open Complexity Rewrite
open Emit (ones)

variable {X : Type} {s : X → Word} {k n B D M N L m i j t u : X → ℕ}
    {p e : X → Powers} {c : X → Coefs}

theorem loc_space {a b : X → ℕ → ℕ}
    (hk : Space s (fun x => ones (k x))) (hn : Space s (fun x => ones (n x)))
    (hB : Short s B) (hN : Short s N) (ha : Columns s a) (hb : Columns s b)
    (ba : ∀ x j, j < k x → a x j < B x+1) (bb : ∀ x j, j < n x → b x j < N x+1) :
    Short s (fun x => loc (k x) (n x) (B x) (N x) (a x) (b x)) :=
  addr_space hn hN (hB.succ.pack hk ha (fun _ => Nat.succ_pos _) ba) hb bb

theorem start_space (hk : Space s (fun x => ones (k x))) (hn : Space s (fun x => ones (n x)))
    (hB : Short s B) (hM : Short s M) (hN : Short s N) (hi : Short s i) (hj : Short s j)
    (mb : ∀ x, M x ≤ B x) :
    Short s (fun x => start (k x) (n x) (B x) (M x) (N x) (i x) (j x)) := by
  apply loc_space (a := fun x => digits (M x) (j x / (N x + 1)))
    (b := fun x => unit (i x) (j x % (N x + 1))) hk hn hB hN
  · intro Y v x r ctx hr
    exact digits_space (hM.lift x ctx) ((hj.div hN.succ).lift x ctx) hr
  · intro Y v x r ctx hr
    exact unit_space (hi.lift x ctx) ((hj.rem hN.succ).lift x ctx) hr
  · exact fun x _ _ => (Nat.mod_lt _ (Nat.succ_pos _)).trans_le (Nat.succ_le_succ (mb x))
  · intro x r _
    unfold unit
    split
    · exact Nat.mod_lt _ (Nat.succ_pos _)
    · exact Nat.succ_pos _

theorem goal_space (hk : Space s (fun x => ones (k x))) (hn : Space s (fun x => ones (n x)))
    (hB : Short s B) (hD : Short s D) (hN : Short s N)
    (hp : FastPowers s p) (he : FastPowers s e) (hu : Short s u) (ht : Short s t) :
    Short s (fun x => goal (k x) (n x) (B x) (D x) (N x) (p x) (e x) (u x) (t x)) := by
  let r (x : X) := pivot (n x) (D x) (N x) (u x) - 1
  have hr : Short s r := (pivot_space hn hD hN hu).sub (Short.const s 1)
  apply loc_space (a := fun x => Param.next (n x) (B x) (N x) (p x) (u x) (r x) (t x))
    (b := fun x => nextExp (D x) (N x) (r x) (digits (N x) (u x)) (e x (r x) (t x))) hk hn hB hN
  · intro Y v x j ctx hj
    have b := hB.lift x ctx
    have old := digits_space b ((head_space hn hN hu).lift x ctx) hj
    have add := hp x ctx (hr.lift x ctx) (ht.lift x ctx) hj
    exact (old.add add).rem b.succ
  · intro Y v x j ctx hj
    have b := hN.lift x ctx
    have old := digits_space b (hu.lift x ctx) hj
    have cut := unit_space (hr.lift x ctx) (hD.succ.lift x ctx) hj
    have add := he x ctx (hr.lift x ctx) (ht.lift x ctx) hj
    exact ((old.sub cut).add add).rem b.succ
  · exact fun _ _ _ => Nat.mod_lt _ (Nat.succ_pos _)
  · exact fun _ _ _ => Nat.mod_lt _ (Nat.succ_pos _)

theorem step_space (hk : Space s (fun x => ones (k x))) (hn : Space s (fun x => ones (n x)))
    (hB : Short s B) (hD : Short s D) (hN : Short s N) (hL : Short s L)
    (hp : FastPowers s p) (he : FastPowers s e) (hc : Walk.Entries s c) :
    Walk.Entries s (fun x => step (k x) (n x) (B x) (D x) (N x) (L x) (p x) (e x) (c x)) := by
  intro Y v x u w ctx hu hw
  let r (y : Y) := pivot (n (x y)) (D (x y)) (N (x y)) (u y)
  have hr : Short v r := pivot_space (hn.lift x ctx) (hD.lift x ctx) (hN.lift x ctx) hu
  let row (y : Y) (t : ℕ) :=
    if goal (k (x y)) (n (x y)) (B (x y)) (D (x y)) (N (x y)) (p (x y)) (e (x y)) (u y) t = w y
    then c (x y) (r y-1) t else 0
  have terms : IntFamily v row := by
    intro Z a y t hy ht
    have l := ctx.lift y hy
    have g := goal_space (p := fun z => p (x (y z))) (e := fun z => e (x (y z)))
      (hk.lift (x ∘ y) l) (hn.lift (x ∘ y) l) (hB.lift (x ∘ y) l) (hD.lift (x ∘ y) l)
      (hN.lift (x ∘ y) l) (hp.lift (x ∘ y) l) (he.lift (x ∘ y) l) (hu.lift y hy) ht
    have coeff := hc (x ∘ y) l ((hr.lift y hy).sub (Short.const a 1)) ht
    apply (ExactInt.cond (g.eq_bit (hw.lift y hy)) coeff (ExactInt.const a 0)).change
    intro z
    simp [row]
  have fallback := Walk.identity_entry hu hw
  apply (ExactInt.cond hr.zero_bit fallback (terms.sum (hL.lift x ctx))).change
  intro y
  simp [step,r,Walk.identity,row]

theorem matrix_space (hk : Space s (fun x => ones (k x))) (hn : Space s (fun x => ones (n x)))
    (hB : Short s B) (hD : Short s D) (hM : Short s M) (hN : Short s N) (hL : Short s L)
    (hm : Space s (fun x => ones (m x))) (hi : Short s i)
    (hp : FastPowers s p) (he : FastPowers s e) (hc : Walk.Entries s c)
    (dn : ∀ x, D x ≤ N x) (mb : ∀ x, M x ≤ B x) :
    Walk.Entries s (fun x => matrix (k x) (n x) (B x) (D x) (M x) (N x) (L x) (m x) (i x)
      (p x) (e x) (c x)) := by
  let A := fun x => step (k x) (n x) (B x) (D x) (N x) (L x) (p x) (e x) (c x)
  have h : Walk.Entries s A := step_space hk hn hB hD hN hL hp he hc
  intro Y v x a j ctx ha hj
  have l : Walk.Entries v (fun y => A (x y)) := by
    intro Z b y u w sub hu hw
    exact h (x ∘ y) (ctx.lift y sub) hu hw
  have q := hN.lift x ctx
  have w := hm.lift x ctx
  have left := start_space (hk.lift x ctx) (hn.lift x ctx) (hB.lift x ctx) (hM.lift x ctx)
    q (hi.lift x ctx) hj (fun y => mb (x y))
  have right := terminal_space (hn.lift x ctx) (hD.lift x ctx) q ha (fun y => dn (x y))
  exact l.power w q.succ (left.rem (Short.two_pow w)) (right.rem (Short.two_pow w))
    (fun _ => Nat.mod_lt _ (Nat.two_pow_pos _)) (fun _ => Nat.mod_lt _ (Nat.two_pow_pos _))

#print axioms start_space
#print axioms step_space
#print axioms matrix_space
end Bridge.Workspace.Param
