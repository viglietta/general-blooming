import SolverFanBallCover
import SolverSampleFence

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

namespace Fill
open Clear.Order.Layout (Tile Span indices valid)
variable {n : ℕ} {ι : Type}

structure Mesh (ι : Type) (n : ℕ) where
  tile : ι → Span
  ordered : ∀ i, (tile i).a < (tile i).b ∧ (tile i).b < (tile i).c ∧ (tile i).c ≤ n
  closed : ∀ G : ℕ → ℕ → Prop, (∀ i j, G i j ∨ G j i) →
    (∀ i, i < n → G i (i+1)) → G n 0 → ∃ i, complete G (tile i)

def hubs (d : SaddleKin.Side) (h : 0 < n) : Mesh (Tile d n) (2*n+3) where
  tile := indices
  ordered i := by
    obtain ⟨a,b,c⟩ := valid h i
    exact ⟨a,b,by omega⟩
  closed _ := support d h

def rays (h : 2 ≤ n) : Mesh (Fin (n-1)) n where
  tile i := ⟨0,i.val+1,i.val+2⟩
  ordered i := by dsimp only; omega
  closed G one edge last := by
    by_contra! a
    have step (j : ℕ) (hj : 1 < j) (k : j ≤ n) : G 0 j ∧ ¬ G j 0 := by
      induction j with
      | zero => omega
      | succ j ih =>
        have y : G 0 j := by
          by_cases r : 1 < j
          · exact (ih r (by omega)).1
          rw [show j = 1 by omega]
          exact edge 0 (by omega)
        have no : ¬ G (j+1) 0 := by
          intro e
          have m := a ⟨j-1,by omega⟩
          simp only [complete,show j-1+1 = j by omega,show j-1+2 = j+1 by omega] at m
          exact m ⟨y,edge j (by omega),e⟩
        exact ⟨(one _ _).resolve_right no,no⟩
    exact (step n h le_rfl).2 last

def index (n j : ℕ) : Fin (n+1) := ⟨j % (n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem index_value {j : ℕ} (a : j ≤ n) : (index n j).val = j :=
  Nat.mod_eq_of_lt (by omega)

theorem index_ne {i j : ℕ} (a : i < j) (b : j ≤ n) : index n i ≠ index n j := by
  intro e
  have p := congrArg Fin.val e
  rw [index_value (a.le.trans b),index_value b] at p
  exact a.ne p

theorem index_step {i : ℕ} (a : i < n) : index n (i+1) = index n i + 1 := by
  have h : index n i ≠ Fin.last n := by
    intro e
    have p := congrArg Fin.val e
    rw [index_value a.le,Fin.val_last] at p
    exact a.ne p
  apply Fin.ext
  rw [index_value a,Fin.val_add_one,ite_eq_right h,index_value a.le]

theorem index_wrap (n : ℕ) : index n 0 = index n n + 1 := by
  have p : index n n = Fin.last n := Fin.ext (index_value le_rfl)
  apply Fin.ext
  rw [index_value (Nat.zero_le n),Fin.val_add_one,ite_eq_left p]

def Mesh.face (D : Mesh ι n) (X : Fin (n+1) → Point) (i : ι) : Face :=
  ⟨X (index n (D.tile i).a),X (index n (D.tile i).b),X (index n (D.tile i).c)⟩

#print axioms hubs
#print axioms rays
end Fill
end TriangleTree.Book.Jacket
