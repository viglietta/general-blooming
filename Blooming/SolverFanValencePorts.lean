import SolverFanValenceInstall

noncomputable section
namespace TriangleTree.Growth.Valence
open Set
open scoped Classical
set_option maxHeartbeats 325000
set_option maxRecDepth 4096
variable {α β κ ι : Type}

open Book.Jacket Book.Jacket.Casing Book.Clear.Order.Layout
open Blade.Joint (Corner)
open Fill (hubs rays)
variable {n : ℕ}

namespace Ports

abbrev Left (n : ℕ) := Fin n ⊕ (Unit ⊕ Bool)
abbrev Right (n : ℕ) := Option (Fin n ⊕ Bool)

def right (n : ℕ) : Right n → Fin (2*n+3+1)
  | none => Border.bridge n
  | some i => Border.right i

def blade (n : ℕ) : Option (Fin (n+1)) → Fin (n+2+1)
  | none => Fin.last _
  | some i => Border.turn i

theorem left_inj (n : ℕ) : Function.Injective (Border.left (n:=n)) := by
  rintro (i|⟨⟩|(_|_)) (j|⟨⟩|(_|_)) h <;> have e := congrArg Fin.val h <;>
    dsimp [Border.left,Border.odd] at e <;> simp <;> omega

theorem right_inj (n : ℕ) : Function.Injective (right n) := by
  rintro (_|(i|(_|_))) (_|(j|(_|_))) h <;> have e := congrArg Fin.val h <;>
    dsimp [right,Border.right,Border.bridge,Border.odd] at e <;> simp <;> omega

theorem blade_inj (n : ℕ) : Function.Injective (blade n) := by
  rintro (_|i) (_|j) h <;> have e := congrArg Fin.val h <;>
    simp only [blade,Border.turn,Fin.val_last] at e <;> simp <;> omega

def even (i : Fin n) : Fin (2*n+3+1) := ⟨2*i.val,by omega⟩

theorem no_even_left (i : Fin n) : even i ∉ range Border.left := by
  rintro ⟨(j|⟨⟩|(_|_)),h⟩ <;> have e := congrArg Fin.val h <;>
    dsimp [even,Border.left,Border.odd] at e <;> omega

theorem no_even_right (i : Fin n) : even i ∉ range (right n) := by
  rintro ⟨(_|(j|(_|_))),h⟩ <;> have e := congrArg Fin.val h <;>
    dsimp [even,right,Border.right,Border.bridge,Border.odd] at e <;> omega

def spineL (n : ℕ) : Fin (2*n+3+1) := ⟨2*n+1,by omega⟩
def spineR (n : ℕ) : Fin (2*n+3+1) := ⟨2*n,by omega⟩

theorem gapL (n : ℕ) : spineL n ∉ range Border.left := by
  rintro ⟨(j|⟨⟩|(_|_)),h⟩ <;> have e := congrArg Fin.val h <;>
    dsimp [spineL,Border.left,Border.odd] at e <;> omega

theorem gapR (n : ℕ) : spineR n ∉ range (right n) := by
  rintro ⟨(_|(j|(_|_))),h⟩ <;> have e := congrArg Fin.val h <;>
    dsimp [spineR,right,Border.right,Border.bridge,Border.odd] at e <;> omega

theorem gapB (n : ℕ) : 0 ∉ range (blade n) := by
  rintro ⟨(_|j),h⟩ <;> have e := congrArg Fin.val h <;>
    simp only [blade,Fin.val_last,Border.turn,Fin.val_zero] at e <;> omega

#print axioms left_inj
#print axioms right_inj
end Ports
end TriangleTree.Growth.Valence
