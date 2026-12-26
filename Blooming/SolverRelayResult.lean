import SolverRelay
import SolverDescentQuery

namespace Bridge.Workspace.Relay
open Complexity FiniteDrawing.FiniteZero Thom Sweep Set LeanCanny.ETR
open Param Param.Address SourceSpace SingleCut
open scoped Classical
noncomputable section

variable {X : Type} {D : Data X} (d : Sweeps D)

def src (a : Live D) : Port d a := tip (d a).source false
def dst (a : Live D) : Port d a := tip (d a).target false

def win : ℕ → Task D → Bool
  | 0, a => a.base
  | k+1, a =>
    if h : 0 < a.rank then
      let l : Live D := ⟨a,h⟩
      decide (Reach (fun i j => win k (child d l i j) = true) (src d l) (dst d l))
    else a.base

theorem stable (k : ℕ) (a : Task D) (h : a.rank ≤ k) :
    win d k a = win d a.rank a := by
  suffices ∀ b : Task D, ∀ m ≤ k, b.rank ≤ m → win d k b = win d m b from
    this a _ h le_rfl
  clear a h
  induction k with
  | zero =>
    intro b m hm _
    rw [show m = 0 by omega]
  | succ k ih =>
    intro b m hm hb
    by_cases zero : b.rank = 0
    · cases m
      · rw [win,win,dite_eq_right (by omega : ¬0 < b.rank)]
      · rw [win,win,dite_eq_right (by omega : ¬0 < b.rank),
          dite_eq_right (by omega : ¬0 < b.rank)]
    cases m with
    | zero => omega
    | succ m =>
      have pos : 0 < b.rank := by omega
      have eq (i j : Port d ⟨b,pos⟩) :
          win d k (child d ⟨b,pos⟩ i j) = win d m (child d ⟨b,pos⟩ i j) := by
        have step : (child d ⟨b,pos⟩ i j).rank < b.rank := down _ _ _ _
        exact ih _ _ (by omega) (by omega)
      simp only [win,dite_eq_left pos,eq]

def accepts (a : Task D) := win d a.rank a

theorem rule (a : Live D) :
    accepts d a.val = true ↔
      Reach (fun i j => accepts d (child d a i j) = true) (src d a) (dst d a) := by
  have h := a.property
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt h)
  have e : (fun i j => win d k (child d a i j) = true) =
      (fun i j => accepts d (child d a i j) = true) := by
    funext i j
    have lt := down d a i j
    rw [stable d k _ (by omega)]
    rfl
  unfold accepts at *
  rw [hk,win,dite_eq_left h,decide_eq_true_eq]
  exact iff_of_eq (congrArg (fun p => Reach p (src d a) (dst d a)) e)

theorem base {a : Task D} (h : a.rank = 0) : accepts d a = a.base := by
  rw [accepts,h,win]

#print axioms rule
end
end Bridge.Workspace.Relay
