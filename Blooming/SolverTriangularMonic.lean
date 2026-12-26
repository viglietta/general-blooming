import SolverTriangularRatio
import SolverTriangularWeights

namespace Bridge.Workspace.Triangular.Fixed
open Complexity Rewrite FiniteDrawing.FiniteZero.Thom
open Bridge.Emit (ones)

variable {X : Type} {s : X → Word} {k H i L a b : X → ℕ}
    {d : X → ℕ → ℕ} {e : X → Powers} {c : X → Coefs}

theorem radix_access (hk : Space s (fun x => ones (k x))) (hH : Short s H) :
    Short s (fun x => radix (k x) (H x)) :=
  ((Short.const s 2).mul ((Short.ofUnary hk).succ.mul hH.succ)).succ

theorem limit_access (hk : Space s (fun x => ones (k x))) (hH : Short s H) :
    Short s (fun x => limit (k x) (H x)) :=
  (radix_access hk hH).radixPow hk

theorem wgt_access (hk : Space s (fun x => ones (k x))) (hH : Short s H) (hi : Short s i) :
    Short s (fun x => wgt (k x) (H x) (i x)) :=
  (radix_access hk hH).powMin hi (limit_access hk hH)

theorem raised_access (hk : Space s (fun x => ones (k x))) (hH : Short s H)
    (hd : Columns s d) (he : FastPowers s e) :
    FastPowers s (fun x => raiseExp (k x) (H x) (d x) (e x)) := by
  intro Y v x i t j hx hi ht hj
  have K := hk.lift x hx
  have F := hH.lift x hx
  have diff := (limit_access K F).succ.sub ((hd x hx hi).mul (wgt_access K F hi))
  exact (unit_space hi diff hj).add ((he x hx hi ht hj).mul (wgt_access K F hj))

def bound (k H : ℕ) := (limit k H + 1)^k

theorem bound_access (hk : Space s (fun x => ones (k x))) (hH : Short s H) :
    Short s (fun x => bound (k x) (H x)) :=
  (limit_access hk hH).succ.radixPow hk

theorem monic (hk : Space s (fun x => ones (k x))) (hH : Short s H) (hL : Short s L)
    (hd : Columns s d) (he : FastPowers s e) (hc : Walk.Entries s c)
    (ha : Short s a) (hb : Short s b) (la : ∀ x, a x < k x) (lb : ∀ x, b x < k x)
    (shape : ∀ x, TriangularShape (k x) (H x) (L x) (d x) (e x)) :
    ∃ p : X → Poly, PolyAccess s p ∧ ∀ x, p x ≠ 0 ∧ natDegree (p x) ≤ bound (k x) (H x) ∧
      ∀ z : ℕ → ℝ, Satisfies (k x) (L x) (d x) (e x) (c x) z →
        z (b x) ≠ 0 → ∀ r : ℝ, z (a x) = r * z (b x) → (p x).eval r = 0 := by
  obtain ⟨p,hp,spec⟩ := ratio hk (limit_access hk hH) hL (raised_access hk hH hd he) hc
    ha hb (wgt_access hk hH ha) (wgt_access hk hH hb) la lb (fun x => (shape x).bound)
  refine ⟨p,hp,fun x => ⟨(spec x).1,(spec x).2.1,?_⟩⟩
  intro z hz nz r eq
  obtain ⟨v,hv,w⟩ := (shape x).lift hz
  exact (spec x).2.2 v hv (by rwa [w _ (lb x)]) r (by rwa [w _ (la x),w _ (lb x)])

#print axioms bound_access
#print axioms monic
end Bridge.Workspace.Triangular.Fixed
