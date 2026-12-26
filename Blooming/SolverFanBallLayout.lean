import SolverFanBallSkin
import SquarePorts

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

structure Layout (ι : Type) (n : ℕ) where
  atSide : Option ι → Fin (n+1)
  inj : Function.Injective atSide
  gap : ∀ i j, atSide i + 1 ≠ atSide j
  large : 0 < n

namespace Layout
variable {ι : Type} {n : ℕ} (D : Layout ι n) {μ : ℝ}

def shift : Equiv.Perm (Fin (n+1)) :=
  ⟨fun j => j - D.atSide none,fun j => j + D.atSide none,
    fun _ => sub_add_cancel ..,fun _ => add_sub_cancel_right ..⟩

theorem step (j : Fin (n+1)) : D.shift j + 1 = D.shift (j+1) := by
  change j - D.atSide none + 1 = j+1-D.atSide none
  rw [sub_add_eq_add_sub]

def f := D.shift ∘ D.atSide
theorem zero : D.f none = 0 := sub_self _
theorem one : Function.Injective D.f := D.shift.injective.comp D.inj

theorem gap' (i j : Option ι) : D.f i + 1 ≠ D.f j := by
  unfold f Function.comp
  rw [D.step]
  exact D.shift.injective.ne (D.gap _ _)

def H := Square.ports D.f D.zero D.one D.gap' D.large
def free (j : Fin (n+1)) := ∀ i, D.atSide i ≠ j

def rim : Rim Square.L (Fin (n+1)) where
  edge j := Square.edge (D.shift j)
  cont j := (Square.rim D.large).cont (D.shift j)
  depth j := (Square.rim D.large).depth (D.shift j)
  on j := (Square.rim D.large).on (D.shift j)
  full p h := by
    obtain ⟨i,u,a,b⟩ := (Square.rim D.large).full p h
    exact ⟨D.shift.symm i,u,a,by rw [D.shift.apply_symm_apply]; exact b⟩

theorem cyclic (i j : Fin (n+1)) (u v z : ℝ) (a : u ∈ UnitRange) (b : v ∈ UnitRange) :
    D.rim.edge i u z = D.rim.edge j v z ↔ LeafRef.Cyclic i j u v := by
  change Square.edge (D.shift i) u z = Square.edge (D.shift j) v z ↔ _
  rw [Square.edge_eq D.large a b]
  simp only [LeafRef.Cyclic,D.step,D.shift.injective.eq_iff]

def root (M : Profile n μ) := Block.chart M Square.basis Square.exact_box D.rim D.cyclic

theorem root_edge (M : Profile n μ) (i : Fin (n+1)) (u z : ℝ) :
    (D.root M).edge i u z = Square.edge (D.shift i) u z := by
  rw [root,Block.chart_edge]
  rfl

theorem spine (M : Profile n μ) (u z : ℝ) :
    (D.root M).edge (D.atSide none) u z = Square.arc (3*u) z := by
  rw [root_edge,show D.shift (D.atSide none) = 0 from D.zero]
  simp [Square.edge]

theorem port (M : Profile n μ) (i : ι) (u z : ℝ) :
    (D.root M).edge (D.atSide (some i)) u z = D.H.attach i u z := by
  rw [root_edge]
  exact Square.attach D.f D.zero D.one D.gap' D.large i u z

#print axioms port
end Layout
end TriangleTree.Book.Jacket
