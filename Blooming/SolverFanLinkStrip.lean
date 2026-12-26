import SolverFanLinks
import SolverFanPlanBlocks
import SolverWingLayer

noncomputable section
namespace TriangleTree.Crossing.Strip
open Blade.Joint (Entry Link NearJoint Walk universal)
open Budget
open SaddleKin (V coords)
open Balance.Zigzag
open Blade.Joint.Error (Close)
variable {ι : Type} {a b : ι → Face} {r : ℝ} {n : ℕ}
    {g : Fin n → Entry a} {d o : Cut n → V}

structure Diagonals (b : ι → Face) (r : ℝ) (g : Fin n → Entry a) (d o : Cut n → V) : Prop where
  joints : ∀ j, NearJoint b (g (before j)) (g (after j)) (d j) (o j)
    (0,0) (window r) (toll r)
  centers : ∀ j, Close (coords (o j)) (radius r)

namespace Diagonals
variable (h : Diagonals b r g d o)

def hinge (j : Cut n) : Link a b r := (h.joints j).link (h.centers j)

def path (i : Fin n) := ((List.finRange (n-1)).take i.val).map h.hinge

theorem start (p : 0 < n) : h.path (root p) = [] := by simp [path,root]

theorem step (j : Cut n) : h.path (after j) = h.path (before j) ++ [h.hinge j] := by
  have f : j.val < (List.finRange (n-1)).length := by rw [List.length_finRange]; exact j.isLt
  simp only [path,after,before,List.take_succ_eq_append_getElem f,
    List.getElem_finRange,List.map_append,List.map_singleton]
  rfl

theorem length (i : Fin n) : (h.path i).length = i.val := by
  rw [path,List.length_map,List.length_take,List.length_finRange,min_eq_left (by omega)]

theorem walk (i : Fin n) :
    Walk (g (root (Nat.zero_lt_of_lt i.isLt))) (h.path i) (g i) := by
  obtain ⟨k,v⟩ := i
  induction k with
  | zero => rw [show h.path ⟨0,v⟩ = [] from h.start v]; exact .done
  | succ k ih =>
    let j : Cut n := ⟨k,by omega⟩
    change Walk _ (h.path (after j)) (g (after j))
    rw [h.step]
    exact Blade.Joint.Walk.step (ih (by omega)) (h.hinge j) rfl

theorem joins (e : Entry a) (j : Cut n) :
    (universal a b r).Joins e (h.path (before j)) (h.path (after j)) (d j) (o j) (0,0) := by
  rw [h.step]
  exact (universal a b r).joint e _ (h.hinge j) rfl rfl rfl

#print axioms walk
#print axioms joins
end Diagonals
end TriangleTree.Crossing.Strip
