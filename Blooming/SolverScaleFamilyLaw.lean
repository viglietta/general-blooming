import SolverScaleFamilySpace

namespace Bridge.Workspace.ScaleFamily
open Complexity FiniteDrawing.FiniteZero.Thom Finset
open Param (AxisAccess Bivariate BivarNZ)
noncomputable section

def Law {n : ℕ} (D M N : ℕ) (C : ℤ) (G : Fin n → Polar.Table) (i : Fin n) :=
  ∀ t v : ℝ, Bivariate M N (G i) t v = 0 →
    ((A M N C G).eval t * v) ^ (D+1) =
      ∑ b ∈ range (D+1), ∑ j ∈ range (bound n D M + 1),
        (rows D M N C G i b j : ℝ) * t ^ j * ((A M N C G).eval t * v) ^ b

variable {X : Type} {s : X → Word} {M N D n : X → ℕ} {C : X → ℤ}
  {G : ∀ x, Fin (n x) → Polar.Table}

theorem axis (hn : Short s n) (hD : Short s D) (hM : Short s M) (hN : Short s N)
    (hG : AxisAccess s G) (le : ∀ x, N x ≤ D x + 1)
    (hA : PolyAccess s (fun x => A (M x) (N x) (C x) (G x)))
    (hR : Companion.Family s (fun x => R (M x) (N x) (C x) (G x)))
    {Y : Type} {u : Y → Word} (x : Y → X) (i : ∀ y, Fin (n (x y)))
    (ctx : Space u (fun y => s (x y))) (hi : Short u (fun y => (i y).val)) :
    Walk.Entries u (fun y => rows (D (x y)) (M (x y)) (N (x y)) (C (x y)) (G (x y)) (i y)) ∧
    ∀ y, Law (D (x y)) (M (x y)) (N (x y)) (C (x y)) (G (x y)) (i y) := by
  let g := fun y => G (x y) (i y)
  have hg : Walk.Entries u g := hG x i ctx hi
  have hd := d_space (g:=g) (hM.lift x ctx) (hN.lift x ctx) hg
  have hr : PolyAccess u (fun y => R (M (x y)) (N (x y)) (C (x y)) (G (x y)) (i y)) := by
    simpa [Companion.extend] using hR x ctx hi
  obtain ⟨_,entry,eq⟩ := ScaleAxes.equation (c:=fun y => coeff (M (x y)) (g y))
    (hD.lift x ctx) hd (hM.lift x ctx) ((hn.mul hM).lift x ctx)
    (ScaleAxes.input (v:=g) (hM.lift x ctx) hg) hr (hA.lift x ctx)
    (fun y => (d_le _ _ _).trans (le (x y)))
    (fun y => split _ _ _ _ (i y)) (fun _ _ _ => fromCoeffs_degree _ _)
    (fun y => R_degree _ _ _ _ (i y))
  exact ⟨entry,fun y t v root => eq y t v ((trim _ _ _ _ _).trans root)⟩

theorem family (hn : Short s n) (hD : Short s D) (hM : Short s M) (hN : Short s N)
    (hC : ExactInt s C) (hG : AxisAccess s G) (le : ∀ x, N x ≤ D x + 1)
    (pos : ∀ x, 0 < C x) (nz : ∀ x i, BivarNZ (M x) (N x) (G x i)) :
    Short s (fun x => bound (n x) (D x) (M x)) ∧
    PolyAccess s (fun x => A (M x) (N x) (C x) (G x)) ∧
    Companion.Family s (fun x => R (M x) (N x) (C x) (G x)) ∧
    AxisAccess s (fun x => rows (D x) (M x) (N x) (C x) (G x)) ∧
    ∀ x, A (M x) (N x) (C x) (G x) ≠ 0 ∧
      natDegree (A (M x) (N x) (C x) (G x)) ≤ n x*M x ∧
      ∀ i, R (M x) (N x) (C x) (G x) i ≠ 0 ∧
        natDegree (R (M x) (N x) (C x) (G x) i) ≤ n x*M x ∧
        Law (D x) (M x) (N x) (C x) (G x) i := by
  have a := A_space (G:=G) hn hM hN hC hG
  have r : Companion.Family s (fun x => R (M x) (N x) (C x) (G x)) :=
    R_space hn hM hN hC hG
  refine ⟨ScaleAxes.bound_space hD hM (hn.mul hM),a,r,?_,?_⟩
  · intro Y u x i ctx hi
    exact (axis (G:=G) hn hD hM hN hG le a r x i ctx hi).1
  · intro x
    refine ⟨A_ne (pos x) (nz x),A_degree _ _ _ _,fun i =>
      ⟨R_ne (pos x) (nz x) i,R_degree _ _ _ _ _,?_⟩⟩
    exact (axis (G:=G) hn hD hM hN hG le a r (fun _ : Unit => x) (fun _ => i)
      (Space.id (fun _ => s x)) (Short.const _ i.val)).2 ()

end
#print axioms family
end Bridge.Workspace.ScaleFamily
