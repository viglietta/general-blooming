import SolverFanPlanBlocks
import SolverFanPlanBlade
import SolverWingItinerary

noncomputable section
namespace TriangleTree.Blade.Joint
open SaddleKin (V coords)
open SaddleShell (Point Placement)
open FreeNet (Spin turnAt)
open Error (Close allowance slope)
set_option maxHeartbeats 340000

variable {ι α : Type} {a b : ι → Face} {D : FiniteDrawing.Data α}
    {rule : SaddleShell.ContactPolicy} {j : ι → α}
    {e f : Entry a} {d o : V} {z : Spin} {W cost : ℝ}

variable {J : Type}
namespace Plan
variable {m : ℕ} {P : Plan a b J W cost} {u : Fin m → J} {l : List J}

def toLevel (l : List J) (u : Fin m → J) (k : Fin (m+1)) :=
  l ++ ((List.finRange m).take k.val).map u

@[simp] theorem root_level (l : List J) (u : Fin m → J) :
    toLevel l u 0 = l := by simp [toLevel]

theorem add_level (l : List J) (u : Fin m → J) (k : Fin m) :
    toLevel l u k.succ = toLevel l u k.castSucc ++ [u k] := by
  have h : k.val < (List.finRange m).length := by rw [List.length_finRange]; exact k.isLt
  simp only [toLevel,Fin.val_succ,Fin.val_castSucc,List.take_succ_eq_append_getElem h,
    List.getElem_finRange,List.map_append,List.append_assoc,List.map_singleton]
  rfl

theorem levels (l : List J) (u : Fin m → J) (k : Fin (m+1)) :
    (toLevel l u k).length = l.length + k.val := by
  rw [toLevel,List.length_append,List.length_map,List.length_take,List.length_finRange,
    min_eq_left (Nat.le_of_lt_succ k.isLt)]

theorem walk {root : Entry a} {site : Fin (m+1) → Entry a}
    (first : Itinerary P.before P.after root l (site 0))
    (left : ∀ k, P.before (u k) = site k.castSucc)
    (right : ∀ k, P.after (u k) = site k.succ) (k : Fin (m+1)) :
    Itinerary P.before P.after root (toLevel l u k) (site k) := by
  induction k using Fin.induction with
  | zero => rwa [root_level]
  | succ j ih =>
    rw [add_level]
    refine Crossing.Strip.join ih ?_
    rw [← left j,← right j]
    exact .next .done

variable {root : Entry a} {C : Chain m} {i : Fin (m+1) → ι}
    {δ : ℝ} {v : P.Display δ}

def from_spokes (u : Fin m → J)
    (seen : ∀ k, v.item (i k) = some ⟨root,toLevel l u k,C.face k⟩)
    (flat : ∀ k, P.z (u k) = (0,0))
    (fixed : ∀ k : Fin m, ∃ t, (C.face k.succ).apex = line (P.d (u k)) (P.o (u k)) t)
    (joined : ∀ k : Fin m, ∃ t, (C.face k.succ).lo = line (P.d (u k)) (P.o (u k)) t) :
    Fan v root l C i where
  path := toLevel l u
  root_path := root_level l u
  seen := seen
  beginAt k := by
    induction k using Fin.induction with
    | zero => rw [root_level]
    | succ j ih => rw [add_level,P.still _ _ (flat j),ih]
  apex k := by rw [add_level]; exact P.keeps_step _ (fixed k)
  spoke k := by rw [add_level]; exact P.keeps_step _ (joined k)

#print axioms from_spokes
#print axioms walk
end Plan
end TriangleTree.Blade.Joint
