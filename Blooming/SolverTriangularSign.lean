import SolverTriangularDensePoint
import SolverWeightFamily

namespace Bridge.Workspace.Triangular.Dense
open Complexity Finset Rewrite FiniteDrawing.FiniteZero Thom
open Bridge.Emit (ones)
noncomputable section

variable {X : Type} {s : X → Word} {k d : X → ℕ}
    {A : X → ℕ → ℤ} {z : ∀ x, Fin (k x) → ℝ}
    {F : ∀ x, (Fin (k x) → ℝ) → ℝ}

theorem grid_sign (hk : Space s (fun x => ones (k x))) (hd : Short s d)
    (hc : IntFamily s A) (hz : VectorRead s z)
    (deg : ∀ x, Degree (d x) (F x)) (grid : ∀ x u, F x (Grid.point Fin.val (d x) u) = (A x u : ℝ)) :
    ExactInt s (fun x => signed (F x (z x))) := by
  obtain ⟨w,hw,mom⟩ := Grid.family hd
  let C (x : X) := Grid.extract (k x) (d x) (w x) (fun _ => A x) 0
  have coeff : IntFamily s C := by
    have entries : Walk.Entries s (fun x _ => A x) := by
      intro Y t x i j hx _ hj
      exact hc x hx hj
    intro Y t x i hx hi
    exact Grid.extract_space (w:=w) (f:=fun x _ => A x) hk hd hw entries x hx (Short.const t 0) hi
  obtain ⟨M,N,c,a,hM,hN,e,ha,ok⟩ := hz.realize hk
  apply (point_space (q:=c) (c:=C) hk hd coeff hM hN e ha).change
  intro x
  let T := Polar.point (k x) (M x) (N x) (c x) (a x)
  have h := Symbolic.plain_eval (deg x) (mom x) T
  have back : (fun i : Fin (k x) => T i.val) = z x := funext (ok x)
  have eq : eval (k x) (d x) (C x) T =
      (Grid.scale (d x) (w x) : ℝ)^(k x) * F x (z x) := by
    rw [back] at h
    simpa only [eval,C,Grid.extract,Int.cast_sum,Int.cast_mul,Symbolic.plain,grid] using h
  rw [eq,signed_mul,signed_pos (pow_pos (Grid.scale_real_pos (mom x)) _),one_mul]

#print axioms grid_sign
end
end Bridge.Workspace.Triangular.Dense
