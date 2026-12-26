import SolverFanBallOrder
import SolverTreeSkin
import SolverFanBallLine

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

open Growth Growth.Cover Output
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
open FanSample.Deck (vertices)
open Clear.Order.Layout (Tile)
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

namespace Border
variable {n : ℕ} {ι : Type} (e : ι ≃ Fin n)

def odd (j : Fin n) : Fin (2*n+3+1) := ⟨2*j.val+1,by omega⟩

def left : Fin n ⊕ (Unit ⊕ Bool) → Fin (2*n+3+1)
  | .inl j => odd j
  | .inr (.inl _) => ⟨2*n,by omega⟩
  | .inr (.inr false) => ⟨2*n+3,by omega⟩
  | .inr (.inr true) => ⟨2*n+2,by omega⟩

def bridge (n : ℕ) : Fin (2*n+3+1) := ⟨2*n+2,by omega⟩

def right : Fin n ⊕ Bool → Fin (2*n+3+1)
  | .inl j => odd j
  | .inr false => ⟨2*n+1,by omega⟩
  | .inr true => ⟨2*n+3,by omega⟩

theorem left_iff (i : Fin (2*n+3+1)) :
    (Layout.support .left e).free i ↔ ∃ k, left k = i := by
  rw [Layout.free_iff]
  simp only [Clear.Order.Layout.upper]
  constructor
  · rintro ⟨a,b⟩
    by_cases h : i.val < 2*n
    · have v := b h
      exact ⟨.inl ⟨i.val/2,by omega⟩,Fin.ext (by dsimp [left,odd]; omega)⟩
    by_cases t : i.val = 2*n
    · exact ⟨.inr (.inl ()),Fin.ext t.symm⟩
    by_cases r : i.val = 2*n+3
    · exact ⟨.inr (.inr false),Fin.ext r.symm⟩
    exact ⟨.inr (.inr true),Fin.ext (show 2*n+2 = i.val by omega)⟩
  rintro ⟨j,rfl⟩
  rcases j with j|_|(_|_) <;> dsimp [left,odd] <;> omega

theorem right_iff (i : Fin (2*n+3+1)) :
    (Layout.support .right e).free i ↔ bridge n = i ∨ ∃ k, right k = i := by
  rw [Layout.free_iff]
  simp only [Clear.Order.Layout.upper]
  constructor
  · rintro ⟨a,b⟩
    by_cases h : i.val < 2*n
    · have v := b h
      exact .inr ⟨.inl ⟨i.val/2,by omega⟩,Fin.ext (by dsimp [right,odd]; omega)⟩
    by_cases t : i.val = 2*n+2
    · exact .inl (Fin.ext t.symm)
    by_cases r : i.val = 2*n+1
    · exact .inr ⟨.inr false,Fin.ext r.symm⟩
    exact .inr ⟨.inr true,Fin.ext (show 2*n+3 = i.val by omega)⟩
  rintro (rfl|⟨j,rfl⟩)
  · dsimp [bridge]; omega
  rcases j with j|(_|_) <;> dsimp [right,odd] <;> omega

def turn (j : Fin (n+1)) : Fin (n+2+1) := ⟨j.val+1,by omega⟩

theorem fan_iff (i : Fin (n+2+1)) :
    i ≠ 0 ↔ i = Fin.last (n+2) ∨ ∃ j, turn (n:=n) j = i := by
  constructor
  · intro t
    by_cases h : i = Fin.last (n+2)
    · exact .inl h
    have x : i.val ≠ n+2 := fun k => h (Fin.ext k)
    have a : i.val ≠ 0 := fun k => t (Fin.ext k)
    exact .inr ⟨⟨i.val-1,by omega⟩,Fin.ext (by dsimp [turn]; omega)⟩
  rintro (rfl|⟨j,rfl⟩) h <;> have z := congrArg Fin.val h <;>
    simp only [Fin.val_zero,Fin.val_last,turn] at z <;> omega

#print axioms left_iff
#print axioms right_iff
#print axioms fan_iff
end Border
end TriangleTree.Book.Jacket
