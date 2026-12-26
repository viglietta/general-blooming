import SolverTreeBoundary
import SolverTreePorts
import SolverTreeReverse

namespace TriangleTree.Growth
open Relation Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 180000

open Book Book.Clear.Order.Layout Book.Output
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096

namespace Cover
variable {k : ℕ} (I : SingleCut.Instance k)

def sideL : BorderL I → ℕ
  | .inl i => 2*i.val+1
  | .inr (.inl _) => 2*Fintype.card (A I)
  | .inr (.inr true) => 2*Fintype.card (A I)+2
  | .inr (.inr false) => 2*Fintype.card (A I)+3

def sideR : BorderR I → ℕ
  | .inl j => 2*j.val+1
  | .inr false => 2*Fintype.card (B I)+1
  | .inr true => 2*Fintype.card (B I)+3

theorem free_left (e : BorderL I) : Page.includes (portL I e).2 (sideL I e) := by
  let n := Fintype.card (A I)
  rcases e with i|(_|b)
  · rw [portL,sideL]
    by_cases a : i.val+1 = n
    · rw [ite_eq_left a]
      change Page.includes (Tile.lip (d:=.left) (n:=n) rfl) (2*i.val+1)
      rw [Page.includes,Page.next,ite_eq_right (by omega)]
      exact ⟨.inl (show 2*i.val+1 = 2*n-1 by omega),.inr (.inl
        (show 2*i.val+1+1 = 2*n by omega))⟩
    rw [ite_eq_right a]
    exact Page.gap .left i (.inl (lt_of_le_of_ne i.isLt a))
  · change Page.includes (Tile.lip (d:=.left) (n:=n) rfl) (2*n)
    rw [Page.includes,Page.next,ite_eq_right (by omega)]
    exact ⟨.inr (.inl rfl),.inr (.inr rfl)⟩
  cases b
  · exact Page.tail .left n
  change Page.includes (extra .left n true) (2*n+2)
  rw [Page.includes,Page.next,ite_eq_right (by omega)]
  exact ⟨.inr (.inl rfl),.inr (.inr rfl)⟩

theorem free_right (e : BorderR I) : Page.includes (portR I e) (sideR I e) := by
  let n := Fintype.card (B I)
  rcases e with j|b
  · exact Page.gap .right j (.inr rfl)
  cases b
  · change Page.includes (extra .right n false) (2*n+1)
    rw [Page.includes,Page.next,ite_eq_right (by omega)]
    exact ⟨.inr (.inl rfl),.inr (.inr rfl)⟩
  exact Page.tail .right n

theorem seam : Page.includes (Page.endcap (Fintype.card (B I))) (2*Fintype.card (B I)+2) := by
  rw [Page.includes,Page.next,ite_eq_right (by omega)]
  exact ⟨.inr (.inl rfl),.inr (.inr rfl)⟩

#print axioms free_left
#print axioms free_right
#print axioms seam
end Cover
end
end TriangleTree.Growth
