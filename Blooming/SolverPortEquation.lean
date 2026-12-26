import SolverPortChoice

namespace Bridge.Workspace.PortChoice
open Complexity FiniteDrawing.FiniteZero Thom Param Filter Topology Set
open scoped Classical
noncomputable section

def AxisLaw (M N : ℕ) (g : Polar.Table) (a : ℝ) (p : Poly) :=
  let r := BandLimit.order M N g a
  ∀ y, Bivariate (M-r) N (BandLimit.table g r) a y = 0 → p.eval y = 0

def swapped (g : Polar.Table) : Polar.Table := fun i j => g j i

theorem swap_eval (M N : ℕ) (g : Polar.Table) (a y : ℝ) :
    Bivariate N M (swapped g) y a = Bivariate M N g a y :=
  (Sweep.transpose_value N M (fun j i => (g j i : ℝ)) a y).symm

theorem horizontal {M N : ℕ} {g : Polar.Table} {a y : ℝ} {p : Poly}
    (h : AxisLaw M N g a p) (ny : p.eval y ≠ 0) :
    ∃ b ≤ M, JetFamily.atLevel N (swapped g) y b ≠ 0 := by
  by_contra! all
  have lim : a ∈ closure (Ioi a) := by rw [closure_Ioi]; exact self_mem_Ici
  apply ny
  apply h
  refine BandLimit.one_sided (I:=Ioi a) (y:=fun _ => y)
    (by simp) lim tendsto_const_nhds ?_
  intro t _
  rw [← swap_eval]
  change value M (JetFamily.atLevel N (swapped g) y) t = 0
  apply Finset.sum_eq_zero
  intro i hi
  rw [all i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),zero_mul]

variable {X : Type} {s : X → Word} {a : X → ℝ}
    {M N D : X → ℕ} {g : X → Polar.Table} {p : X → Poly}

theorem equation (A : LevelCode s a) (hM : Short s M) (hN : Short s N)
    (hg : Walk.Entries s g) (nz : ∀ x, BivarNZ (M x) (N x) (g x)) :
    ∃ p d, RootList s p d ∧ ∀ x, AxisLaw (M x) (N x) (g x) (a x) (p x) := by
  let r x := BandLimit.order (M x) (N x) (g x) (a x)
  have hr : Short s r := BandLimit.order_space (g:=g) (a:=a) hM hN hg
    A.coeff A.degree A.bound A.nz A.slot A.read
  obtain ⟨hd,p,hp,ok⟩ := Specialize.effective (g:=fun x => BandLimit.table (g x) (r x))
    A.degree (hM.sub hr) hN A.coeff A.nz A.bound (BandLimit.table_space (g:=g) hg hr)
  refine ⟨p,_,⟨hp,hd,fun x => (ok x).1,fun x => (ok x).2.1⟩,?_⟩
  exact fun x y => (ok x).2.2 (a x) y (A.zero x) (BandLimit.table_live (nz x) (a x))

theorem barriers (P : RootList s p D) (hM : Short s M) (hN : Short s N)
    (hg : Walk.Entries s g) (law : ∀ x, AxisLaw (M x) (N x) (g x) (a x) (p x)) :
    ∃ q d, RootList s q d ∧ ∀ x t y, Bivariate (M x) (N x) (g x) t y = 0 →
      separator (p x) y → (q x).eval t = 0 := by
  have flip : Walk.Entries s (fun x => swapped (g x)) := by
    intro Y u x j i ctx hj hi
    exact hg x ctx hi hj
  obtain ⟨hd,q,hq,ok⟩ := Specialize.effective (g:=fun x => swapped (g x))
    (((Short.const s 2).mul P.degree).sub (Short.const s 1)) hN hM
    (BandSample.access P.coeff P.degree P.bound) (fun x => BandSample.nonzero (P.nz x))
    (fun x => BandSample.degree (P.bound x)) flip
  refine ⟨q,_,⟨hq,hd,fun x => (ok x).1,fun x => (ok x).2.1⟩,?_⟩
  intro x t y e b
  exact (ok x).2.2 y t b.1 (horizontal (law x) b.2) ((swap_eval _ _ _ _ _).trans e)

#print axioms equation
#print axioms barriers
end
end Bridge.Workspace.PortChoice
