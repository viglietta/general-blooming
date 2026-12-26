import SolverTensorRelation
import SolverTensorSpace
import SolverDependence

namespace Bridge.Workspace.Polar
open Complexity Walk
open Emit (ones)

variable {X : Type} {s : X → Word} {k d M N m : X → ℕ} {W : X → Cube} {A : X → ℤ}

theorem matrix_space (hk : Space s (fun x => ones (k x))) (hd : Short s d)
    (hM : Short s M) (hN : Short s N) (hm : Space s (fun x => ones (m x)))
    (hw : WeightAccess s W) :
    Entries s (fun x => matrix (k x) (d x) (M x) (N x) (m x) (W x)) := by
  let L := fun x => links (k x) (d x) (M x+N x) (W x)
  have h : Entries s L := links_space hk hd (hM.add hN) hw
  intro Y u x i j ctx hi hj
  have l : Entries u (fun y => L (x y)) := by
    intro Z v y a b sub ha hb
    exact h (x ∘ y) (ctx.lift y sub) ha hb
  have n := hN.lift x ctx
  have w := hm.lift x ctx
  have z := headCell_space (hk.lift x ctx) (hd.lift x ctx)
    (hM.lift x ctx) n (hj.div n.succ)
  exact l.power w (hj.rem n.succ) (z.rem (Short.two_pow w)) (hi.rem (Short.two_pow w))
    (fun _ => Nat.mod_lt _ (Nat.two_pow_pos _)) (fun _ => Nat.mod_lt _ (Nat.two_pow_pos _))

def Valid (k M N : ℕ) (c : Table) (R : (ℕ → ℝ) → Prop) : Prop :=
  (∃ u < (M+1)^k, ∃ b ≤ N, c u b ≠ 0) ∧
    ∀ z, R z → ∀ T, H k M N c 0 T (dot k T z) = 0

theorem construct (hk : Space s (fun x => ones (k x))) (hd : Short s d)
    (pos : ∀ x, 0 < d x) (ha : ExactInt s A) (nz : ∀ x, A x ≠ 0)
    (hw : WeightAccess s W) :
    ∃ c, Entries s c ∧ ∀ x, Valid (k x) (extent (k x) (d x)) (order (k x) (d x))
      (c x) (Matches (k x) (d x) (A x) (W x)) := by
  let M := fun x => extent (k x) (d x)
  let N := fun x => order (k x) (d x)
  have hn : Short s N := (Short.const s 2).mul (hd.radixPow hk)
  have ht : Short s M := ((Short.const s 2).mul (Short.ofUnary hk)).mul hn
  have rows : Short s (fun x => cells (k x) (d x) (M x+N x)) :=
    ((ht.add hn).succ.radixPow hk).mul (hd.radixPow hk)
  have col : Short s (fun x => cols (k x) (M x) (N x)) :=
    (ht.succ.radixPow hk).mul hn.succ
  obtain ⟨m,hm,bd⟩ := rows.indexWidth
  let g := fun x => matrix (k x) (d x) (M x) (N x) (m x) (W x)
  have entries : Entries s g := matrix_space hk hd ht hn hm hw
  obtain ⟨f,hf,ok⟩ := entries.dependence rows col (fun x => enough (k x) (d x))
  refine ⟨fun x => expand (N x) (A x) (f x),?_,fun x =>
    ⟨expand_ne (nz x) (ok x).1,fun z hz => relation (pos x) (bd x).le hz (ok x).2⟩⟩
  intro Y u x i b ctx hi hb
  exact (hf x ctx ((hi.mul (hn.lift x ctx).succ).add hb)).mul ((ha.lift x ctx).pow hb)

#print axioms construct
end Bridge.Workspace.Polar
