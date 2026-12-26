import SolverPortExact
import SolverBandFlexibleStable

namespace Bridge.Workspace.Param
open Complexity LeanCanny.ETR FiniteDrawing.FiniteZero Thom Sweep Set
noncomputable section

theorem live_occupied {n M N : ℕ} {P h : Term} {g : Fin n → Polar.Table}
    {v : ℝ} {j : Tags (degrees M N g)} (live : Live P h M N g v j) (i : Fin n) :
    AxisLabel.Valid M (degrees M N g i) (g i) v (j i).val := by
  obtain ⟨_,fit,eq⟩ := live
  exact ⟨_,fit i,congrArg (fun l => (l i).val) eq⟩

variable {X : Type} {s : X → Word} {n M N : X → ℕ} {P h : X → Term}
    {g : ∀ x, Fin (n x) → Polar.Table} {l r v : X → ℝ}
    {i : ∀ x, Fin (n x)}
    {j : ∀ x, Interior (P x) (h x) (M x) (N x) (g x) (v x)}

theorem interior_read (u : ∀ x, Interval (P x) (h x) (M x) (N x) (g x) (l x) (r x) (v x))
    (hM : Short s M) (hN : Short s N) (hg : AxisAccess s g)
    (hi : Short s (fun x => (i x).val)) (hj : Short s (fun x => ((j x).val (i x)).val))
    {t : X → ℝ} (T : LevelCode s t) (ht : ∀ x, t x ∈ Ioo (l x) (r x)) :
    Nonempty (LevelCode s (fun x => ((u x).track (j x)).σ (t x) (i x))) := by
  have law : Walk.Entries s (fun x => g x (i x)) := hg id i (Space.id s) hi
  have hd := degrees_space (i:=i) hM hN hg hi
  have top (x : X) : ∃ b ≤ degrees (M x) (N x) (g x) (i x),
      JetFamily.atLevel (M x) (g x (i x)) (t x) b ≠ 0 :=
    ⟨_,le_rfl,((u x).consistent (i x)).lead (t x) (ht x)⟩

  have ok := (AxisLabel.effective (g:=fun x => g x (i x)) T hM hd law top hj).2
    (fun x => live_occupied ((u x).live_at (ht x) (j x).property) (i x))
  have same : (fun x => ((u x).track (j x)).σ (t x) (i x)) =
      fun x => route (M x) (g x) (degrees (M x) (N x) (g x)) (j x).val (t x) (i x) :=
    funext fun x => congrFun (prolong_eq ((u x).following (j x)).1.cont (ht x)) (i x)
  rw [same]
  exact ok

set_option maxHeartbeats 500000 in
theorem endpoint_read (u : ∀ x, Interval (P x) (h x) (M x) (N x) (g x) (l x) (r x) (v x))
    (hM : Short s M) (hN : Short s N) (hg : AxisAccess s g)
    (hi : Short s (fun x => (i x).val)) (hj : Short s (fun x => ((j x).val (i x)).val))
    (L : LevelCode s l) (R : LevelCode s r) (d : Bool) :
    Nonempty (LevelCode s (fun x => ((u x).track (j x)).port d (i x))) := by
  let T x := (u x).track (j x)
  have endCode : Nonempty (LevelCode s (fun x => (T x).edge d)) := by
    cases d
    · exact ⟨L⟩
    · exact ⟨R⟩
  obtain ⟨A⟩ := endCode
  have side (x : X) : (T x).edge d = l x ∨ (T x).edge d = r x := by
    cases d
    · exact Or.inl rfl
    · exact Or.inr rfl

  refine PortChoice.exact_end (γ:=fun x t => (T x).σ t (i x)) (g:=fun x => g x (i x))
    L R A (fun x => (u x).inside.1.trans (u x).inside.2) side hM
    (degrees_space (i:=i) hM hN hg hi) (hg id i (Space.id s) hi)
    (fun x => live_rows (u x).live (i x)) ?_
    (fun x => BandLimit.route_equation (u x) (j x) (i x)) ?_
  · intro x
    have cont : ContinuousOn (T x).σ (Icc (l x) (r x)) := (T x).sec.cont
    exact (continuous_apply (i x)).comp_continuousOn cont
  · exact fun _ => interior_read (i:=i) (j:=j) u hM hN hg hi hj

#print axioms endpoint_read
end
end Bridge.Workspace.Param
