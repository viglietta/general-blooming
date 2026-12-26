import SolverContactRadiusGrid
import SolverContactRadiusInterpolate

namespace Bridge.Workspace.Envelope
open Complexity Finset FiniteDrawing.FiniteZero Thom
open Param (Bivariate BivarNZ)
noncomputable section

def size (M N d n H : ℕ) := M+N+d+n*(H+H)

variable {X : Type} {s : X → Word} {M N d n H : X → ℕ}
    {p : X → Poly} {g : X → Polar.Table} {G : X → ℕ → Polar.Table}

theorem combine (hM : Short s M) (hN : Short s N) (hg : Walk.Entries s g)
    (live : ∀ x, BivarNZ (M x) (N x) (g x)) (h : RootList s p d)
    (hn : Short s n) (hH : Short s H) (hG : Walk.Sequence s G)
    (nz : ∀ x, ∀ j < n x, BivarNZ (H x) (H x) (G x j)) :
    let D x := size (M x) (N x) (d x) (n x) (H x)
    ∃ q : X → Polar.Table, Walk.Entries s q ∧ ∀ x, BivarNZ (D x) (D x) (q x) ∧
      ∀ v t, (Bivariate (M x) (N x) (g x) v t = 0 ∨ (p x).eval t = 0 ∨
        ∃ j < n x, Bivariate (H x) (H x) (G x j) v t = 0) →
        Bivariate (D x) (D x) (q x) v t = 0 := by
  intro D
  have hD : Short s D := ((hM.add hN).add h.degree).add (hn.mul (hH.add hH))
  obtain ⟨u,hu,eval⟩ := endpoint h
  let F (x : X) (v t : ℝ) := Bivariate (M x) (N x) (g x) v t * (p x).eval t *
    ∏ j ∈ range (n x), Bivariate (H x) (H x) (G x j) v t
  let f (x : X) (v t : ℕ) := grid (M x) (N x) (g x) v t * u x v t *
    ∏ j ∈ range (n x), grid (H x) (H x) (G x j) v t
  have bd (x : X) : Plane (D x) (F x) :=
    ((Plane.of_table (live x)).mul (eval x).1).mul
      (Plane.prod (f:=fun j => Bivariate (H x) (H x) (G x j)) (n x)
        fun j hj => Plane.of_table (nz x j hj))
  have read : Walk.Entries s f := by
    intro Y z x v t ctx hv ht
    exact ((grid_space (g:=g) hM hN hg x ctx hv ht).mul (hu x ctx hv ht)).mul
      (many_space (G:=G) hH hH hG hn x ctx hv ht)
  have ok (x : X) (v t : ℕ) : (f x v t : ℝ) = F x v t := by
    simp only [f,F,Int.cast_mul,Int.cast_prod,grid_eval,(eval x).2]
  obtain ⟨q,hq,law⟩ := interpolate (f:=f) (F:=F) hD read bd ok
  refine ⟨q,hq,fun x => ⟨(law x).1,?_⟩⟩
  intro v t root
  apply (law x).2
  unfold F
  rcases root with a|b|⟨j,hj,c⟩
  · rw [a,zero_mul,zero_mul]
  · rw [b,mul_zero,zero_mul]
  · apply mul_eq_zero_of_right
    exact prod_eq_zero (mem_range.mpr hj) c

#print axioms combine
end
end Bridge.Workspace.Envelope
