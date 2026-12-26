import SolverBoxSyntaxDefs

namespace Bridge.Workspace.BoxSyntax
open LeanCanny.ETR FiniteDrawing.FiniteZero
open FiniteDrawing.FiniteZero.Boundary (feasible)
open FiniteDrawing.FiniteZero.Boundary.Syntax (env slot total total_eval env_low env_space)
open Extremum (box center)

open Metric
noncomputable section
variable {k m e : ℕ} {f h : Term}

def Spec (k m e : ℕ) (f h : Term)
    (F : DataP k e → (Fin k → ℝ) → (Fin m → ℝ) → ℝ) (H : (Fin k → ℝ) → ℝ) : Prop :=
  (∀ p : DataP k e, ∀ t (z : Spatial k m) y,
    f.eval (env p t z y) = F p (base k m z) (aux k m z)) ∧
  (∀ p : DataP k e, ∀ t (z : Spatial k m) y, h.eval (env p t z y) = H (base k m z))

def sideCost (k m : ℕ) (T : ℕ → ℝ) (z : Spatial k m) (i : Fin k) :=
  (base k m z i - T (i.val+1))^2 + (slack k m z i)^2 - (T 0)^2

theorem env_param (p : DataP k e) (t : ℝ) (z : Spatial k m) (y : ℝ)
    (j : ℕ) (hj : j < params k e) :
    env p t z y j = Formula.extend p j := by simp [env,Formula.extend,hj]

theorem side_eval (p : DataP k e) (t : ℝ) (z : Spatial k m) (y : ℝ) (i : Fin k) :
    (side k m e i.val).eval (env p t z y) = (sideCost k m (Formula.extend p) z i)^2 := by
  let a : Fin (vars k m) := ⟨i.val,by unfold vars; omega⟩
  let b : Fin (vars k m) := ⟨k+m+i.val,by unfold vars; omega⟩
  have ea : env p t z y (slot (params k e) i.val) = base k m z i := env_space p t z y a
  have eb : env p t z y (slot (params k e) (k+m+i.val)) = slack k m z i := env_space p t z y b
  dsimp only [side]
  rw [square_eval,minus_eval,Term.eval,square_eval,minus_eval,Term.eval,Term.eval,
    square_eval,Term.eval,square_eval,Term.eval,ea,eb,
    env_param p t z y (i.val+1) (by unfold params; omega),
    env_param p t z y 0 (by unfold params; omega)]
  rfl

theorem radius_eval (p : DataP k e) (t : ℝ) (z : Spatial k m) (y : ℝ) :
    (radius k m e).eval (env p t z y) = ((last k m z)^2 - Formula.extend p 0)^2 := by
  let a : Fin (vars k m) := ⟨k+m+k,by unfold vars; omega⟩
  have ea : env p t z y (slot (params k e) (k+m+k)) = last k m z := env_space p t z y a
  rw [radius,square_eval,minus_eval,square_eval,Term.eval,Term.eval,ea,
    env_param p t z y 0 (by unfold params; omega)]

variable {F : DataP k e → (Fin k → ℝ) → (Fin m → ℝ) → ℝ} {H : (Fin k → ℝ) → ℝ}

theorem Spec.eval (ok : Spec k m e f h F H) (p : DataP k e) (t : ℝ) (z : Spatial k m) (y : ℝ) :
    (lift k m e f h).eval (env p t z y) =
      (F p (base k m z) (aux k m z))^2 + (H (base k m z) - p ⟨k+1,by unfold params; omega⟩)^2 +
      (((last k m z)^2 - Formula.extend p 0)^2 +
        ∑ i, (sideCost k m (Formula.extend p) z i)^2) := by
  rw [lift,Term.eval,Term.eval,square_eval,square_eval,minus_eval,Term.eval,
    ok.1,ok.2,Term.eval,radius_eval,total_eval,← Fin.sum_univ_eq_sum_range]
  have ev : env p t z y (k+1) = p ⟨k+1,by unfold params; omega⟩ :=
    env_low p t z y ⟨k+1,by unfold params; omega⟩
  simp only [ev,side_eval p t z y]

theorem Spec.encode (ok : Spec k m e f h F H) (p : DataP k e) (t : ℝ)
    (z : Spatial k m) (y : ℝ) :
    (lift k m e f h).eval (env p t z y) = cost k m e f h p z := by
  rw [cost,ok.eval,ok.eval]

theorem Spec.zero (ok : Spec k m e f h F H) (p : DataP k e) (z : Spatial k m) :
    cost k m e f h p z = 0 ↔
      (F p (base k m z) (aux k m z) = 0 ∧ H (base k m z) = p ⟨k+1,by unfold params; omega⟩) ∧
      (last k m z)^2 = Formula.extend p 0 ∧ ∀ i, sideCost k m (Formula.extend p) z i = 0 := by
  rw [cost,ok.eval]
  have side : 0 ≤ ∑ i, (sideCost k m (Formula.extend p) z i)^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [add_eq_zero_iff_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (add_nonneg (sq_nonneg _) side),add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
      add_eq_zero_iff_of_nonneg (sq_nonneg _) side,Finset.sum_sq_eq_zero_iff]
  simp [sub_eq_zero]

theorem Spec.feasible_iff (ok : Spec k m e f h F H) (p : DataP k e) :
    p ∈ feasible (cost k m e f h) ↔
      ∃ x ∈ box {x | ∃ a, F p x a = 0} (Formula.extend p), H x = p ⟨k+1,by unfold params; omega⟩ := by
  let T := Formula.extend p
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨⟨inK,v⟩,rad,each⟩ := (ok.zero p z).mp hz
    have hr : 0 ≤ T 0 := (sq_nonneg _).trans_eq rad
    refine ⟨base k m z,⟨⟨aux k m z,inK⟩,?_⟩,v⟩
    rw [mem_closedBall,dist_pi_le_iff hr]
    intro i
    rw [Real.dist_eq]
    exact abs_le_of_sq_le_sq
      ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq (sub_eq_zero.mp (each i))) hr
  · rintro ⟨x,⟨⟨a,inK⟩,inBox⟩,v⟩
    have hr : 0 ≤ T 0 := dist_nonneg.trans (mem_closedBall.mp inBox)
    let s := fun i : Fin k => Real.sqrt ((T 0)^2 - (x i - T (i.val+1))^2)
    refine ⟨pack x a s (Real.sqrt (T 0)),(ok.zero _ _).mpr ?_⟩
    simp only [pack_base,pack_aux,pack_last]
    refine ⟨⟨inK,v⟩,Real.sq_sqrt hr,fun i => ?_⟩
    have le := (dist_pi_le_iff hr).mp (mem_closedBall.mp inBox) i
    rw [Real.dist_eq] at le
    have le2 : (x i - T (i.val+1))^2 ≤ (T 0)^2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg hr]; exact le)
    change sideCost k m T _ i = 0
    rw [sideCost,pack_base,pack_slack]
    simp only [s,Real.sq_sqrt (sub_nonneg.mpr le2),add_sub_cancel,sub_self]

#print axioms Spec.encode
#print axioms Spec.feasible_iff
end

end Bridge.Workspace.BoxSyntax
