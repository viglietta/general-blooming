import SolverSampleShellBay
import SolverSampleShellDuel

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample Layout Spread
set_option maxHeartbeats 340000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {k : ℕ} {I : SingleCut.Instance k} {μ : ℝ}

open Growth Growth.Cover Output Set
open TriangleTree.Blade.Joint (Corner)
open FanSample.Deck (vertices)
set_option synthInstance.maxHeartbeats 100000

namespace Bay
open Station
variable {n : ℕ}

theorem hook_injective : Function.Injective (hook (n:=n)) := by
  rintro (i|⟨⟩) (j|⟨⟩) h
  all_goals
    have v := congrArg Fin.val h
    simp [hook,Border.turn,Fin.ext_iff] at v ⊢
  all_goals omega

theorem left_injective : Function.Injective (Border.left (n:=n)) := by
  rintro (i|⟨⟩|(_|_)) (j|⟨⟩|(_|_)) h
  all_goals
    have v := congrArg Fin.val h
    simp [Border.left,Border.odd,Fin.ext_iff] at v ⊢
  all_goals omega

theorem right_injective : Function.Injective (Border.right (n:=n)) := by
  rintro (i|(_|_)) (j|(_|_)) h
  all_goals
    have v := congrArg Fin.val h
    simp [Border.right,Border.odd,Fin.ext_iff] at v ⊢
  all_goals omega

theorem choices {ι : Type} (C : Profile n μ) (B : Option (Fin (n+1)))
    (m : ι → Fin (n+1)) (g : Function.Injective m) (a : ι → Bool)
    {x y : Option ι}
    (p : Live ⟨_,C,B,x.map fun i => (a i,m i)⟩)
    (q : Live ⟨_,C,B,y.map fun i => (a i,m i)⟩)
    (h : x ≠ y) :
    Pairing ⟨_,C,B,x.map fun i => (a i,m i)⟩ ⟨_,C,B,y.map fun i => (a i,m i)⟩ := by
  apply local_pair _ _ p q
  intro e
  rcases x with _|i <;> rcases y with _|j
  · exact h rfl
  · cases e
  · cases e
  exact h (congrArg some (g (congrArg Prod.snd (Option.some.inj e))))

#print axioms left_injective
#print axioms choices
end Bay
end TriangleTree.Book.Jacket
