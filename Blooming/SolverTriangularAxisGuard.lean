import SolverTriangularAxisMenu

namespace Bridge.Workspace.Triangular.LocalAxis
open Complexity FiniteDrawing.FiniteZero
open Bridge.Emit (ones)
noncomputable section

def earlier (i k M N : ℕ) (c : Polar.Table) : Menu i where
  count := (M+1)*(M+1)
  deg := k*M+M+N
  eqn w := if lt : k < i then terminal lt M N c (w%(M+1)) (w/(M+1)) else fun _ _ => 0
  grid w H t := if k < i then terminalGrid i k M N c (w%(M+1)) (w/(M+1)) H t else 0
  degree j d hi := by
    by_cases h : k < i
    · simp only [h,↓reduceDIte]
      exact terminal_degree h _ _ _ _ _ d hi
    · simp only [h,↓reduceDIte]
      exact (Degree.const _).raise (Nat.zero_le _)
  sample j H t := by
    by_cases h : k < i
    · simpa only [h,↓reduceDIte,↓reduceIte] using
        grid_eq h M N c (j%(M+1)) (j/(M+1)) H t
    · simp [h]

theorem earlier_root {i k M N : ℕ} {c : Polar.Table} {z : Fin i → ℝ} {v : ℝ} :
    (earlier i k M N c).Root z v ↔ ∃ lt : k < i, (menu lt M N c).Root z v := by
  by_cases h : k < i
  · simp [Menu.Root,earlier,menu,h]
  · simp [Menu.Root,earlier,h]

variable {X : Type} {s : X → Word} {i k M N : X → ℕ} {c : X → Polar.Table}

theorem earlier_read (hi : Short s i) (hk : Space s (fun x => ones (k x)))
    (hM : Short s M) (hN : Short s N) (hc : Walk.Entries s c) :
    Menu.Read s (fun x => earlier (i x) (k x) (M x) (N x) (c x)) := by
  refine ⟨hM.succ.mul hM.succ,(((Short.ofUnary hk).mul hM).add hM).add hN,?_⟩
  intro Y v x w H t ctx hw hH ht
  have left := hM.lift x ctx
  have entries : Walk.Entries v (fun y => c (x y)) := by
    intro Z u y l b hy hl hb
    exact hc (x ∘ y) (ctx.lift y hy) hl hb
  have read := terminalGrid_space (c:=fun y => c (x y)) (hi.lift x ctx) (hk.lift x ctx) left
    (hN.lift x ctx) entries (hw.rem left.succ) (hw.div left.succ) hH ht
  have ok := ((Short.ofUnary hk).lift x ctx).lt_bit (hi.lift x ctx)
  apply (ExactInt.cond ok read (ExactInt.const v 0)).change
  intro y
  simp [earlier]

#print axioms earlier_read
#print axioms earlier_root
end
end Bridge.Workspace.Triangular.LocalAxis
