import SolverScaleEliminate
import SolverGapCut

namespace Bridge.Workspace.Scale
open Complexity FiniteDrawing.FiniteZero.Thom Param Finset
open Emit (ones)
noncomputable section

def cap (n M U D : ℕ) := degree n D M U + n*M

variable {X : Type} {s : X → Word} {n M N R U D : X → ℕ}
  {G : ∀ x, Fin (n x) → Polar.Table} {p : X → ℕ → Poly} {e : X → ℕ → ℕ → ℕ} {C : X → ℤ}

theorem test_cut {test : ∀ x, ℝ → (Fin (n x) → ℝ) → ℝ}
    (hn : Space s (fun x => ones (n x)))
    (hM : Short s M) (hN : Short s N) (hR : Short s R) (hU : Short s U) (hD : Short s D)
    (hg : AxisAccess s G) (nz : ∀ x i, BivarNZ (M x) (N x) (G x i))
    (hp : PolyFamily s p) (he : Rewrite.FastPowers s (fun x _ => e x))
    (le : ∀ x, N x ≤ D x + 1) (even : ∀ x, ∃ m, D x = 2*m)
    (de : ∀ x l, l < R x → Rewrite.weight (n x) (e x l) ≤ D x)
    (dp : ∀ x l, l < R x → natDegree (p x l) ≤ U x)
    (pos : ∀ x, 0 < C x)
    (spec : ∀ x t z, (C x : ℝ)*test x t z = (∑ l ∈ range (R x), (p x l).eval t *
      Polar.mon (n x) (LeanCanny.ETR.Formula.extend z) (e x l))) :
    Short s (fun x => cap (n x) (M x) (U x) (D x)) ∧
    ∃ cut : X → Poly, PolyAccess s cut ∧ ∀ x, cut x ≠ 0 ∧
      natDegree (cut x) ≤ cap (n x) (M x) (U x) (D x) ∧
      ∀ t, (cut x).eval t ≠ 0 → Extremum.ValueGap (fun v r => ∃ z,
        (∀ i, Bivariate (M x) (N x) (G x i) v (z i) = 0) ∧ test x v z = r) t := by
  obtain ⟨hH,hK,hA,c,hc,h⟩ := eliminate (G:=G) (p:=p) (e:=e) hn hM hN hR hU hD hg nz hp he le even de dp
  refine ⟨hH.add ((Short.ofUnary hn).mul hM),?_⟩
  exact GapCut.effective (D:=D) (test:=test) (q:=c)
    (root:=fun x t z => ∀ i, Bivariate (M x) (N x) (G x i) t (z i) = 0)
    hH hK hc (fun x => (h x).2.2.1) hA (fun x => (h x).1) (fun x => (h x).2.1)
    pos (fun x t z rt => (h x).2.2.2 t _ _ z rt (spec x t z))

#print axioms test_cut
end
end Bridge.Workspace.Scale
