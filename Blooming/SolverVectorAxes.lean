import SolverVectorRead
import SolverPortActual

namespace Bridge.Workspace.Param
open Complexity LeanCanny.ETR FiniteDrawing.FiniteZero Thom Sweep
open SectionTerms (onVector locus)
open scoped Classical
noncomputable section

def AllValid {n : ℕ} (M N : ℕ) (g : Fin n → Polar.Table) (v : ℝ)
    (j : Tags (degrees M N g)) :=
  ∀ i, AxisLabel.Valid M (degrees M N g i) (g i) v (j i).val

theorem live_iff {n M N : ℕ} {g : Fin n → Polar.Table} {v : ℝ} {P h : Term}
    {j : Tags (degrees M N g)} :
    Live P h M N g v j ↔ AllValid M N g v j ∧
      route M g (degrees M N g) j v ∈ fiber (locus n P) (onVector n h) v := by
  constructor
  · exact fun live => ⟨live_occupied live, live.1⟩
  · rintro ⟨valid,mem⟩
    refine ⟨mem,fun i => (rootAt_spec (valid i)).1,?_⟩
    exact funext fun i => Fin.ext (rootAt_spec (valid i)).2

variable {X : Type} {s : X → Word} {n M N : X → ℕ} {P h : X → Term}
    {g : ∀ x, Fin (n x) → Polar.Table} {l r v : X → ℝ}
    {j : ∀ x, Tags (degrees (M x) (N x) (g x))}

theorem valid_axis (u : ∀ x, Interval (P x) (h x) (M x) (N x) (g x) (l x) (r x) (v x))
    (V : LevelCode s v) (hM : Short s M) (hN : Short s N) (hg : AxisAccess s g)
    (hj : TagAccess s j)
    {Y : Type} {t : Y → Word} (x : Y → X) (i : ∀ y, Fin (n (x y)))
    (ctx : Space t (fun y => s (x y))) (hi : Short t (fun y => (i y).val)) :
    let ok (y : Y) := AxisLabel.Valid (M (x y)) (degrees (M (x y)) (N (x y)) (g (x y)) (i y))
      (g (x y) (i y)) (v (x y)) (j (x y) (i y)).val
    Space t (fun y => [decide (ok y)]) ∧
    ((∀ y, ok y) → Nonempty (LevelCode t (fun y =>
      route (M (x y)) (g (x y)) (degrees (M (x y)) (N (x y)) (g (x y))) (j (x y)) (v (x y)) (i y)))) := by
  have table : Walk.Entries t (fun y => g (x y) (i y)) := hg x i ctx hi
  have d := ScaleFamily.d_space (g:=fun y => g (x y) (i y))
    (hM.lift x ctx) (hN.lift x ctx) table
  exact AxisLabel.effective (g:=fun y => g (x y) (i y)) (V.lift x ctx) (hM.lift x ctx)
    d table (fun y => ⟨_,le_rfl,((u (x y)).consistent (i y)).lead _ (u (x y)).inside⟩)
    (hj x i ctx hi)

#print axioms valid_axis
end
end Bridge.Workspace.Param
