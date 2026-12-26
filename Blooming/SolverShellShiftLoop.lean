import SolverShellShiftTrail
import PolygonBoundaryLabels

noncomputable section
namespace FreeNet.Distributed.DividerSpine.Trail
open SaddlePolygon SaddlePolygon.Boundary
set_option maxHeartbeats 300000

variable {K : Set Point} {P : Outline K} {a b c : Point} {L : Trail}

structure Loop (P : Outline K) (a : Point) (L : Trail) : Prop where
  openEdge : Consecutive P a (L.pt 0)
  chain : ∀ j, j < L.steps → Consecutive P (L.pt j) (L.pt (j+1))
  closeEdge : Consecutive P (L.pt L.steps) a
  unique : L.Every (fun p => p ≠ a)

theorem Run.close (h : Run P false L b c)
    (inward : Consecutive P a b) (outward : Consecutive P c a)
    (avoid : L.Every (fun p => p ≠ a)) : Loop P a L :=
  ⟨by rw [h.first]; exact inward,fun j t => h.chain j t,
   by rw [h.last]; exact outward,avoid⟩

namespace Loop

variable (h : Loop P a L)
def start : P.Vertex := ⟨a,(step_vertices (P:=P) (s:=false) (a:=a)
  (b:=L.pt 0) h.openEdge).1⟩

private theorem advance {v : P.Vertex} (e : v.val = b) (w : Consecutive P b c) :
    (P.next v).val = c := by
  obtain ⟨u,f,g⟩ := w
  rw [show v = u from Subtype.ext (e.trans f.symm),g]

theorem follow (j : ℕ) (u : j ≤ L.steps) :
    (P.next^[j+1] h.start).val = L.pt j := by
  induction j with
  | zero => exact advance rfl h.openEdge
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact advance (ih (by omega)) (h.chain j u)

theorem period : P.n h.start + 1 = L.steps+2 := by
  have g : Function.IsPeriodicPt P.next (L.steps+2) h.start := by
    change P.next^[L.steps+2] h.start = h.start
    rw [Function.iterate_succ_apply']
    exact Subtype.ext (advance (h.follow _ le_rfl) h.closeEdge)
  have d := g.minimalPeriod_le (by omega)
  rw [← P.period] at d
  apply le_antisymm d
  by_contra! lt
  have e := h.follow (P.n h.start) (by omega)
  rw [P.period,Function.iterate_minimalPeriod] at e
  exact h.unique _ (by omega : P.n h.start ≤ L.steps) e.symm

def wrap (a : Point) (L : Trail) (j : ℕ) := if j = 0 then a else L.pt (j-1)

theorem label (t : P.Index h.start) : (P.labels h.start t).val = wrap a L t.val := by
  have u := t.isLt
  have p := h.period
  change (P.next^[t.val] h.start).val = _
  cases z : t.val with
  | zero => rfl
  | succ j =>
    simp only [wrap,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
    exact h.follow j (by omega)

#print axioms label
end Loop
end FreeNet.Distributed.DividerSpine.Trail
