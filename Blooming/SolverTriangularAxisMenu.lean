import SolverTriangularAxisTerminal

namespace Bridge.Workspace.Triangular.LocalAxis
open Complexity Finset Rewrite FiniteDrawing.FiniteZero.Thom
open Bridge.Emit (ones)
noncomputable section

variable {X : Type} {s : X → Word} {i k M N A r H t : X → ℕ} {c : X → Polar.Table}

theorem terminalGrid_space (hi : Short s i) (hk : Space s (fun x => ones (k x)))
    (hM : Short s M) (hN : Short s N) (hc : Walk.Entries s c)
    (hA : Short s A) (hr : Short s r) (hH : Short s H) (ht : Short s t) :
    ExactInt s (fun x => terminalGrid (i x) (k x) (M x) (N x) (c x) (A x) (r x) (H x) (t x)) := by
  let f (x : X) (b l : ℕ) := entry (k x) (M x) (c x) (A x) b l (H x) (t x)
  let part (x : X) (b : ℕ) :=
    (∑ u ∈ range (M x-r x+1), intDiff (f x b) (r x) u * (digits (H x) (t x) (k x) : ℤ)^u) *
      (digits (H x) (t x) (i x) : ℤ)^b
  have lo := (digits_space hH ht (Short.ofUnary hk)).exactInt
  have hi' := (digits_space hH ht hi).exactInt
  have data : IntFamily s part := by
    intro Y v x b hx hb
    have base : IntFamily v (fun y => f (x y) (b y)) := by
      intro Z u y l hy hl
      have co := hx.lift y hy
      have table : Walk.Entries u (fun z => c ((x ∘ y) z)) := by
        intro V w z a i' hz ha hi''
        exact hc ((x ∘ y) ∘ z) (co.lift z hz) ha hi''
      exact entry_space (c:=fun z => c ((x ∘ y) z))
        (hk.lift (x ∘ y) co) (hM.lift (x ∘ y) co) table (hA.lift (x ∘ y) co)
        (hb.lift y hy) hl (hH.lift (x ∘ y) co) (ht.lift (x ∘ y) co)
    have jetFamily : IntFamily v (fun y => intDiff (f (x y) (b y)) (r (x y))) :=
      base.iteratedDerivative (hr.lift x hx)
    have partialSum : IntFamily v (fun y l => intDiff (f (x y) (b y)) (r (x y)) l *
        (digits (H (x y)) (t (x y)) (k (x y)) : ℤ)^l) := by
      intro Z u y l hy hl
      exact (jetFamily y hy hl).mul ((lo.lift (x ∘ y) (hx.lift y hy)).pow hl)
    exact (partialSum.sum ((hM.sub hr).succ.lift x hx)).mul ((hi'.lift x hx).pow hb)
  exact data.sum hN.succ

def menu {i k : ℕ} (lt : k < i) (M N : ℕ) (c : Polar.Table) : Menu i where
  count := (M+1)*(M+1)
  deg := k*M+M+N
  eqn w := terminal lt M N c (w%(M+1)) (w/(M+1))
  grid w := terminalGrid i k M N c (w%(M+1)) (w/(M+1))
  degree _ := terminal_degree lt _ _ _ _ _
  sample _ := grid_eq lt _ _ _ _ _

theorem menu_read (lt : ∀ x, k x < i x) (hi : Short s i)
    (hk : Space s (fun x => ones (k x))) (hM : Short s M) (hN : Short s N)
    (hc : Walk.Entries s c) :
    Menu.Read s (fun x => menu (lt x) (M x) (N x) (c x)) := by
  refine ⟨hM.succ.mul hM.succ,(((Short.ofUnary hk).mul hM).add hM).add hN,?_⟩
  intro Y v x w H' t' ctx hw hH ht
  have left := hM.lift x ctx
  have entries : Walk.Entries v (fun y => c (x y)) := by
    intro Z u y l b hy hl hb
    exact hc (x ∘ y) (ctx.lift y hy) hl hb
  exact terminalGrid_space (c:=fun y => c (x y)) (hi.lift x ctx) (hk.lift x ctx) left
    (hN.lift x ctx) entries (hw.rem left.succ) (hw.div left.succ) hH ht

#print axioms menu_read
end
end Bridge.Workspace.Triangular.LocalAxis
