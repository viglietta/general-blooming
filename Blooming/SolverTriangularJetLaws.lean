import SolverTriangularTensorPairsRead
import SolverTriangularAxisPad
import SolverRelayLaws

namespace Bridge.Workspace.Triangular.LocalAxis
open Complexity
open Bridge.Emit (ones)
noncomputable section

def jetMenu {n m N : ℕ} (k M : ℕ) (cap : N ≤ 2^m) (c : Fin n → Polar.Table) :=
  Menu.batch (fun i => pairMenu k M cap (pad c i)) n
    ((M+N+1)^4 * Tensor.Frame.count 1 m) (Tensor.Frame.budget 1 m N (k*M+M))
    (fun _ => le_rfl)

variable {X : Type} {s : X → Word} {k n M m N : X → ℕ}
    {c : ∀ x, Fin (n x) → Polar.Table}

theorem jetMenu_read (hn : Space s (fun x => ones (n x)))
    (hk : Space s (fun x => ones (k x))) (hM : Short s M) (hN : Short s N)
    (hc : Param.AxisAccess s c) (hm : Space s (fun x => ones (m x)))
    (cap : ∀ x, N x ≤ 2^m x) :
    Menu.Read s (fun x => jetMenu (k x) (M x) (cap x) (c x)) := by
  have dim := Short.ofUnary hn
  apply Menu.batch_read (M:=fun x j => pairMenu (k x) (M x) (cap x) (pad (c x) j))
    dim ((pair_size hM hN).mul (frame_count hm)) (pair_degree hk hM hN hm) _ (fun _ _ => le_rfl)
  intro Y v x j ctx hj
  have axes : Param.AxisAccess v (fun y => c (x y)) := by
    intro Z w y i hy hi a b z l u hz hl hu
    exact hc (x ∘ y) i (ctx.lift y hy) hi z hz hl hu
  exact pairMenu_read (c:=fun y => pad (c (x y)) (j y)) (hk.lift x ctx)
    (hM.lift x ctx) (hN.lift x ctx) (pad_space (c:=fun y => c (x y)) (dim.lift x ctx) axes hj)
    (hm.lift x ctx) (fun y => cap (x y))

theorem jetLaws : Relay.JetLaws := by
  intro X s n k M N c hn hk hM hN hc
  obtain ⟨m,hm,wide⟩ := hN.indexWidth
  have cap : ∀ x, N x ≤ 2^m x := fun x => (wide x).le
  refine ⟨_,jetMenu_read (c:=c) hn hk hM hN hc hm cap,?_⟩
  intro x z g live I op clear i
  apply stable (cap:=cap x) (live i) op
  intro t ht bad
  apply clear t ht
  unfold jetMenu
  have pos : 0 < (M x+N x+1)^4 * Tensor.Frame.count 1 (m x) :=
    Nat.mul_pos (pow_pos (Nat.succ_pos _) _) (Tensor.Frame.count_pos 1 (m x))
  refine (Menu.root_batch (M:=fun j => pairMenu (k x) (M x) (cap x) (pad (c x) j))
    (r:=n x) (d:=Tensor.Frame.budget 1 (m x) (N x) (k x*M x+M x))
    (bound:=fun _ => le_rfl) pos (fun _ => rfl)).mpr ⟨i.val,i.isLt,?_⟩
  rw [pad_eq]
  exact bad

#print axioms jetLaws
end
end Bridge.Workspace.Triangular.LocalAxis
