import SolverWingPrefix
import SolverFanJointEntry

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open Balance.Zigzag Book.Attach
namespace Strip
variable {n : ℕ} {X : Type} [DecidableEq X] (e : X ≃ Fin n)

open Blade.Joint
variable {T : Type}

theorem join {J : Type} {P Q : J → T} {u v w : T} {l m : List J}
    (p : Itinerary P Q u l v) (q : Itinerary P Q v m w) :
    Itinerary P Q u (l ++ m) w := by
  induction p with
  | done => exact q
  | next _ ih => exact .next (ih q)

def before (j : Cut n) : Fin n := ⟨j.val,by omega⟩
def after (j : Cut n) : Fin n := ⟨j.val+1,by omega⟩
def station (i : Fin n) : Fin n := ⟨depth i,by have t := i.isLt; have := within i; omega⟩
def root (p : 0 < n) : Fin n := ⟨0,p⟩

theorem follow (g : Fin n → T) (j : Fin n) :
    Itinerary (g ∘ before) (g ∘ after) (g (root (Nat.zero_lt_of_lt j.isLt)))
       ((List.finRange (n-1)).take j.val) (g j) := by
  obtain ⟨i,h⟩ := j
  induction i with
  | zero => exact .done
  | succ i ih =>
    let a : Cut n := ⟨i,by omega⟩
    have k : i < (List.finRange (n-1)).length := by rw [List.length_finRange]; omega
    change Itinerary _ _ _ ((List.finRange (n-1)).take (i+1)) _
    rw [List.take_succ_eq_append_getElem k,List.getElem_finRange]
    exact join (ih (by omega)) (show Itinerary (g ∘ before) (g ∘ after)
      (g (before a)) [a] (g (after a)) from .next .done)

theorem itinerary (g : Fin n → T) (x : X) :
    Itinerary (g ∘ before) (g ∘ after) (g (root (Nat.zero_lt_of_lt (e x).isLt)))
      (incoming e x) (g (station (e x))) := by
  rw [incoming_prefix]
  exact follow g (station (e x))

#print axioms itinerary
end Strip
end TriangleTree.Crossing
