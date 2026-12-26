import SolverContactRadiusCombine
import SolverContactRadiusPowers
import SolverTriangularAxisTop

namespace Bridge.Workspace.Envelope
open Complexity FiniteDrawing.FiniteZero Thom
open Param (Bivariate BivarNZ AxisAccess)
open Triangular.LocalAxis (Live axis top top_le)
open Emit (ones)
noncomputable section

structure Expanded (k M N B C D : ℕ) (p : Poly) (c g q : Polar.Table) : Prop where
  live : BivarNZ D D q
  ordinary : ∀ v t, Bivariate B C g v t = 0 → Bivariate D D q v t = 0
  endpoint : ∀ v t, p.eval t = 0 → Bivariate D D q v t = 0
  fixed : ∀ z : Fin k → ℝ, (∀ i, p.eval (z i) = 0) → Live M N (axis M N c z) →
    ∀ v t, Extremum.twoValue N M (axis M N c z) v t = 0 → Bivariate D D q v t = 0

def total (k M N B C d : ℕ) := size B C d (M+1) (width k M N d)

variable {X : Type} {s : X → Word} {n k M N B C d : X → ℕ} {p : X → Poly}

theorem total_space (hk : Space s (fun x => ones (k x)))
    (hM : Short s M) (hN : Short s N) (hB : Short s B) (hC : Short s C) (hd : Short s d) :
    Short s (fun x => total (k x) (M x) (N x) (B x) (C x) (d x)) := by
  have w := (bounds hk hM hN hd).2.1
  exact ((hB.add hC).add hd).add (hM.succ.mul (w.add w))

theorem one {c g : X → Polar.Table} (hk : Space s (fun x => ones (k x)))
    (hM : Short s M) (hN : Short s N) (hB : Short s B) (hC : Short s C)
    (h : RootList s p d) (hc : Walk.Entries s c) (hg : Walk.Entries s g)
    (nz : ∀ x, BivarNZ (B x) (C x) (g x)) :
    ∃ q : X → Polar.Table, Walk.Entries s q ∧ ∀ x,
      Expanded (k x) (M x) (N x) (B x) (C x) (total (k x) (M x) (N x) (B x) (C x) (d x))
        (p x) (c x) (g x) (q x) := by
  obtain ⟨G,hG,law⟩ := powers (c:=c) hk hM hN h hc
  have w := (bounds hk hM hN h.degree).2.1
  obtain ⟨q,hq,ok⟩ := combine (G:=G) (g:=g) hB hC hg nz h hM.succ w hG
    (fun x j hj => (law x j (Nat.le_of_lt_succ hj)).1)
  refine ⟨q,hq,fun x => ⟨(ok x).1,fun v t e => (ok x).2 v t (Or.inl e),
    fun v t e => (ok x).2 v t (Or.inr (Or.inl e)),?_⟩⟩
  intro z roots live v t zero
  have le := top_le (M x) (N x) (c x) z
  exact (ok x).2 v t (Or.inr (Or.inr
    ⟨_,Nat.lt_succ_of_le le,(law x _ le).2 z roots live v t zero⟩))

theorem axes {c g : ∀ x, Fin (n x) → Polar.Table}
    (hn : Space s (fun x => ones (n x))) (hk : Space s (fun x => ones (k x)))
    (hM : Short s M) (hN : Short s N) (hB : Short s B) (hC : Short s C)
    (h : RootList s p d) (hc : AxisAccess s c) (hg : AxisAccess s g)
    (nz : ∀ x i, BivarNZ (B x) (C x) (g x i)) :
    ∃ D, Short s D ∧ ∃ q : ∀ x, Fin (n x) → Polar.Table, AxisAccess s q ∧ ∀ x i,
      Expanded (k x) (M x) (N x) (B x) (C x) (D x) (p x) (c x i) (g x i) (q x i) := by
  have inp : Space (Polar.request s n) (fun a => pairWords (s a.1) (ones a.2.val)) := Space.id _
  have ctx := inp.fstField
  let idx (a : (x : X) × Fin (n x)) := a.2
  have index := Short.ofUnary inp.sndField
  obtain ⟨q,read,ok⟩ := one (c:=fun a : (x : X) × Fin (n x) => c a.1 a.2) (g:=fun a => g a.1 a.2)
    (hk.lift Sigma.fst ctx) (hM.lift Sigma.fst ctx) (hN.lift Sigma.fst ctx)
    (hB.lift Sigma.fst ctx) (hC.lift Sigma.fst ctx) (h.lift Sigma.fst ctx)
    (hc Sigma.fst idx ctx index) (hg Sigma.fst idx ctx index) (fun a => nz a.1 a.2)
  refine ⟨_,total_space hk hM hN hB hC h.degree,fun x i => q ⟨x,i⟩,?_,fun x i => ok ⟨x,i⟩⟩
  intro Y u x i sub hi Z v y a b sub' ha hb
  have r := Space.onesOfShort hi (hn.lift x sub) (fun w => (i w).isLt.le)
  exact read (fun w => ⟨x (y w),i (y w)⟩) ((sub.pair r).lift y sub') ha hb

#print axioms axes
end
end Bridge.Workspace.Envelope
