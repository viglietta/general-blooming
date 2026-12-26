import SolverTensorAddress
import SolverCompanionSpace
import SolverRadixSpace

namespace Bridge.Workspace.Polar
open Complexity Finset Rewrite
open Emit (ones)
open FiniteDrawing.FiniteZero.Thom
noncomputable section

variable {X : Type} {s : X → Word} {k d B M N i j u : X → ℕ}

def WeightAccess (s : X → Word) (W : X → Cube) : Prop :=
  ∀ {Y : Type} {t : Y → Word} (x : Y → X) {i a b : Y → ℕ},
    Space t (fun y => s (x y)) → Short t i → Short t a → Short t b →
      ExactInt t (fun y => W (x y) (i y) (a y) (b y))

private theorem raw_pack {b v : X → ℕ} {p : X → ℕ → ℕ}
    (hb : Short s b) (hk : Space s (fun x => ones (k x)))
    (hp : Columns s p) (hv : Short s v) (bd : ∀ x i, p x i ≤ v x) :
    Short s (fun x => Radix.pack (b x) (k x) (p x)) := by
  let base (x : X) := b x + v x + 1
  have cap : Short s (fun x => (base x) ^ k x) := (hb.add hv).succ.radixPow hk
  have le (x) (j) (hj : j ≤ k x) : b x ^ j ≤ base x ^ k x :=
    (Nat.pow_le_pow_left (show b x ≤ base x by unfold base; omega) j).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) hj)
  apply (Short.ofUnary hk).boundedFoldOn cap (v := fun x j => Radix.pack (b x) j (p x))
    (fun x j a => a + p x j * min (base x ^ k x) (b x ^ j))
  · exact (Short.const s 0).change fun _ => by simp [Radix.pack]
  · intro Y t x j a ctx hj ha
    exact ha.add ((hp x ctx hj).mul ((hb.lift x ctx).powMin hj (cap.lift x ctx)))
  · intro x j hj
    rw [Radix.pack_succ,min_eq_right (le x j hj.le)]
  · intro x j hj
    have alt : Radix.pack (base x) j (p x) < base x ^ j :=
      Radix.pack_lt _ _ _ (Nat.succ_pos _) fun i _ => by
        unfold base
        have := bd x i
        omega
    apply le_trans _ (alt.le.trans (Nat.pow_le_pow_right (Nat.succ_pos _) hj))
    exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (show b x ≤ base x by unfold base; omega) _)

theorem headCell_space (hk : Space s (fun x => ones (k x)))
    (hd : Short s d) (hM : Short s M) (hN : Short s N) (hu : Short s u) :
    Short s (fun x => headCell (k x) (d x) (M x) (N x) (u x)) := by
  have fields : Columns s (fun x => digits (M x) (u x)) := by
    intro Y t x j ctx hj
    exact (hM.succ.lift x ctx).radixGet (hu.lift x ctx) hj
  have params := Short.pack (p:=fun x => digits (M x) (u x)) (hM.add hN).succ hk
    fields (fun _ => Nat.succ_pos _) (fun x j _ => by
      exact (Nat.mod_lt _ (Nat.succ_pos (M x))).trans_le (Nat.succ_le_succ (Nat.le_add_right _ _)))
  apply (params.mul (hd.radixPow hk)).change
  intro x
  simp [headCell,place,Radix.pack]

theorem nextCell_space (hk : Space s (fun x => ones (k x))) (hd : Short s d)
    (hB : Short s B) (hu : Short s u) (hi : Short s i) (hj : Short s j) :
    Short s (fun x => nextCell (k x) (d x) (B x) (u x) (i x) (j x)) := by
  let p := fun x => inc (params (k x) (d x) (B x) (u x)) (i x)
  let e := fun x => setExp (coords (d x) (u x)) (i x) (j x)
  have hp : Columns s p := by
    intro Y t x a ctx ha
    have first := (hB.succ.lift x ctx).radixGet ((hu.div (hd.radixPow hk)).lift x ctx) ha
    apply (Short.cond (ha.eq_bit (hi.lift x ctx)) first.succ first).change
    intro y
    simp [p,inc,params,digits]
  have he : Columns s e := by
    intro Y t x a ctx ha
    have last := (hd.lift x ctx).radixGet (hu.lift x ctx) ha
    apply (Short.cond (ha.eq_bit (hi.lift x ctx)) (hj.lift x ctx) last).change
    intro y
    simp [e,setExp,coords]
  have size1 (x a) : p x a ≤ B x + 1 := by
    have h : params (k x) (d x) (B x) (u x) a < B x + 1 := Nat.mod_lt _ (Nat.succ_pos _)
    unfold p inc
    split <;> omega
  have size2 (x a) : e x a ≤ u x + j x := by
    have h : coords (d x) (u x) a ≤ u x := (Nat.mod_le _ _).trans (Nat.div_le_self _ _)
    unfold e setExp
    split <;> omega
  exact ((raw_pack (p:=p) hB.succ hk hp hB.succ size1).mul (hd.radixPow hk)).add
    (raw_pack (p:=e) hd hk he (hu.add hj) size2)

theorem links_space {W : X → Cube} (hk : Space s (fun x => ones (k x)))
    (hd : Short s d) (hB : Short s B) (hW : WeightAccess s W) :
    Walk.Entries s (fun x => links (k x) (d x) (B x) (W x)) := by
  intro Y t x u v ctx hu hv
  unfold links
  apply IntFamily.sum _ ((Short.ofUnary hk).lift x ctx)
  intro Z r y i hctx hi
  apply IntFamily.sum _ ((hd.lift x ctx).lift y hctx)
  intro T q z j hh hj
  let w := x ∘ y ∘ z
  have f : Space q (fun a => s (w a)) := (ctx.lift y hctx).lift z hh
  have idx := hi.lift z hh
  have uu := (hu.lift y hctx).lift z hh
  have vv := (hv.lift y hctx).lift z hh
  have target := nextCell_space (hk.lift w f) (hd.lift w f) (hB.lift w f) uu idx hj
  have wt := hW w f idx ((hd.lift w f).radixGet uu idx) hj
  apply (ExactInt.cond (target.eq_bit vv) wt (ExactInt.const q 0)).change
  intro a
  simp [w,coords]

def cube {m : ℕ} (P : Fin m → Poly) (d : ℕ) : Cube :=
  fun i a b => if h : i < m then Companion.W P d ⟨i,h⟩ a b else 0

open Companion in
theorem cube_space {P : ∀ x, Fin (k x) → Poly}
    (h : Companion.Family s P) (hk : Short s k) (hd : Short s d)
    (bound : ∀ x i, natDegree (P x i) ≤ d x) :
    WeightAccess s (fun x => cube (P x) (d x)) := by
  intro Y t x i a b ctx hi ha hb
  let other (y : Y) (j : ℕ) := if j = i y then 1 else A (extend (P (x y)) j)
  have family : IntFamily t other := by
    intro Z r y j hy hj
    apply (ExactInt.cond (hj.eq_bit (hi.lift y hy)) (ExactInt.const r 1)
      (h.leading hd bound (x ∘ y) (ctx.lift y hy) hj)).change
    intro z
    simp [other]
  have prod := IntFamily.prod (f:=other) family (hk.lift x ctx)
  have c := C_space (h x ctx hi) (hd.lift x ctx) (fun y => degree_extend (bound (x y)) (i y)) ha hb
  apply (ExactInt.cond (hi.lt_bit (hk.lift x ctx)) (prod.mul c) (ExactInt.const t 0)).change
  intro y
  rw [← Fin.prod_univ_eq_prod_range]
  by_cases good : i y < k (x y)
  · simp [cube,good,W,others,other,extend,Fin.ext_iff]
  · simp [cube,good]

end
#print axioms cube_space
#print axioms links_space
#print axioms headCell_space
end Bridge.Workspace.Polar
