import SolverTriangularGeneral
import SolverTriangularRoots
import SolverPolyProduct

namespace Bridge.Workspace.Triangular.Fixed
open Complexity ConvexUnfolding Rewrite Finset FiniteDrawing.FiniteZero.Thom
open Bridge.Emit (ones)
noncomputable section

variable {X : Type} {s : X → Word} {k H i L : X → ℕ}
    {e : X → Powers} {c : X → Coefs}

theorem guess_access {u : X → ℕ} (hH : Short s H) (hu : Short s u) :
    Columns s (fun x => guess (H x) (u x)) := by
  intro Y v x j hx hj
  exact ((hH.lift x hx).radixGet (hu.lift x hx) hj).succ

def degree (k H : ℕ) := H^k * bound (2*k) H

theorem degree_access (hk : Space s (fun x => ones (k x))) (hH : Short s H) :
    Short s (fun x => degree (k x) (H x)) :=
  (hH.radixPow hk).mul (bound_access ((Space.unaryConst s 2).unaryMul hk) hH)

theorem eliminate (hk : Space s (fun x => ones (k x))) (hH : Short s H) (hL : Short s L)
    (he : FastPowers s e) (hc : Walk.Entries s c) (hi : Short s i) (lt : ∀ x, i x < k x)
    (pos : ∀ x, 0 < H x)
    (low : ∀ x, ∀ a < k x, ∀ t < L x, ∀ j < a, e x a t j ≤ H x) :
    ∃ p : X → Poly, PolyAccess s p ∧ ∀ x, p x ≠ 0 ∧ natDegree (p x) ≤ degree (k x) (H x) ∧
      ∀ z : ℕ → ℝ, Root (k x) (H x) (L x) (e x) (c x) z → (p x).eval (z (i x)) = 0 := by
  let tape := Countdown.code s
  have ctx := Countdown.first s
  have idx := Short.ofWord (Countdown.second s)
  let d (a : X × Word) := guess (H a.1) (Controller.value a.2)
  have hd : Columns tape d := by
    intro Y v y j hy hj
    exact guess_access (hH.lift Prod.fst ctx) idx y hy hj
  have exp : FastPowers tape (fun a => e a.1) := he.lift Prod.fst ctx
  have co : Walk.Entries tape (fun a => c a.1) := by
    intro Y v y u t hy hu ht
    exact hc (Prod.fst ∘ y) (ctx.lift y hy) hu ht
  have fmt (a : X × Word) : Format (k a.1) (H a.1) (L a.1) (d a) (e a.1) := by
    refine ⟨pos _,fun j _ => ⟨Nat.succ_pos _,?_⟩,low _⟩
    exact Nat.mod_lt _ (pos _)
  obtain ⟨p,hp,spec⟩ := triangular (d:=d) (e:=fun a : X × Word => e a.1)
    (c:=fun a => c a.1) (hk.lift Prod.fst ctx) (hH.lift Prod.fst ctx)
    (hL.lift Prod.fst ctx) hd exp co (hi.lift Prod.fst ctx) (fun a => lt a.1) fmt
  have count := hH.radixPow hk
  obtain ⟨w,hw,room⟩ := count.indexWidth
  let arg (x : X) (r : ℕ) := (x,counter (w x) r)
  let Q (x : X) (r : ℕ) := p (arg x r)
  have fam : PolyFamily s Q := by
    intro Y u x r hx hr
    exact hp.lift (fun y => arg (x y) (r y)) (hx.pair (hr.field (hw.lift x hx)))
  refine ⟨_,fam.prod count,fun x => ⟨?_,?_,?_⟩⟩
  · exact prod_induction _ (fun p => p ≠ (0 : Poly)) (fun _ _ => product_ne)
      one_ne_zero (fun r _ => (spec (arg x r)).1)
  · exact prod_degree (Q x) _ _ (fun r _ => (spec (arg x r)).2.1)
  · intro z hz
    obtain ⟨r,hr,sol⟩ := hz.guess_exists (pos x)
    rw [Polynomial.eval_prod]
    apply prod_eq_zero (mem_range.mpr hr)
    apply (spec (arg x r)).2.2 z
    have eq : d (arg x r) = guess (H x) r := by
      unfold d arg
      simp only [counter_value (hr.trans (room x))]
    rw [eq]
    exact sol

#print axioms degree_access
#print axioms eliminate
end
end Bridge.Workspace.Triangular.Fixed
