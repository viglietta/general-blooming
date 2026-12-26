import SolverTriangularSample
import SolverTriangularUniform
import SolverGridSpace
import SolverWeightFamily
import SolverLevelSearch

namespace Bridge.Workspace.Triangular.Fixed
open Complexity ConvexUnfolding Rewrite Finset FiniteDrawing.FiniteZero.Thom
open Bridge.Emit (ones)
noncomputable section

variable {X : Type} {s : X → Word} {k H i : X → ℕ}
    {F : ∀ x, Laws (k x)} {A : X → Coefs}

theorem grid_coordinate (hk : Space s (fun x => ones (k x))) (hH : Short s H)
    (hA : Walk.Entries s A) (ok : ∀ x, Tested (k x) (H x) (F x) (A x))
    (hi : Short s i) (lt : ∀ x, i x < k x) (pos : ∀ x, 0 < H x) :
    ∃ p : X → Poly, RootList s p (fun x => degree (k x) (H x)) ∧
      ∀ x z, LocalRoot (k x) (F x) z → (p x).eval (z (i x)) = 0 := by
  obtain ⟨w,hw,mom⟩ := Grid.family hH
  let e := fun x (_ : ℕ) => Grid.exponent (k x) (H x)
  let c := fun x => Grid.extract (k x) (H x) (w x) (A x)
  have he : FastPowers s e := Grid.exponent_space hk hH
  have hc : Walk.Entries s c := Grid.extract_space (w:=w) (f:=A) hk hH hw hA
  obtain ⟨p,hp,spec⟩ := eliminate (e:=e) (c:=c) hk hH (hH.succ.radixPow hk) he hc hi lt
    pos (fun _ _ _ _ _ _ _ => exp_le _ _ _ _)
  exact ⟨p,⟨hp,degree_access hk hH,fun x => (spec x).1,fun x => (spec x).2.1⟩,
    fun x z hz => (spec x).2.2 z ((ok x).root (mom x) hz)⟩

def total (k H : ℕ) := k * degree k H

theorem grid_all (hk : Space s (fun x => ones (k x))) (hH : Short s H)
    (hA : Walk.Entries s A) (ok : ∀ x, Tested (k x) (H x) (F x) (A x))
    (nonempty : ∀ x, 0 < k x) (pos : ∀ x, 0 < H x) :
    ∃ p : X → Poly, RootList s p (fun x => total (k x) (H x)) ∧
      ∀ x z, LocalRoot (k x) (F x) z → ∀ i < k x, (p x).eval (z i) = 0 := by
  have ctx := Countdown.first s
  have idx := Short.ofWord (Countdown.second s)
  have count := Short.ofUnary hk
  have argIndex := idx.rem (count.lift Prod.fst ctx)
  have data : Walk.Entries (Countdown.code s) (fun x => A x.1) := by
    intro Y u x i j hx hi hj
    exact hA (Prod.fst ∘ x) (ctx.lift x hx) hi hj
  obtain ⟨p,hp,spec⟩ := grid_coordinate (k:=fun x : X × Word => k x.1)
    (A:=fun x => A x.1) (F:=fun x => F x.1) (hk.lift Prod.fst ctx)
    (hH.lift Prod.fst ctx) data (fun x => ok x.1) argIndex (fun x => Nat.mod_lt _ (nonempty _))
    (fun x => pos x.1)
  obtain ⟨w,hw,room⟩ := count.indexWidth
  let arg (x : X) (r : ℕ) := (x,counter (w x) r)
  let Q (x : X) (r : ℕ) := p (arg x r)
  have fam : PolyFamily s Q := by
    intro Y u x r hx hr
    exact hp.coeff.lift (fun y => arg (x y) (r y)) (hx.pair (hr.field (hw.lift x hx)))
  have coeffs := fam.prod count
  refine ⟨_,⟨coeffs,count.mul (degree_access hk hH),?_,?_⟩,?_⟩
  · intro x
    exact prod_induction _ (fun q => q ≠ (0 : Poly)) (fun _ _ => product_ne)
      one_ne_zero (fun r _ => hp.nz (arg x r))
  · intro x
    exact prod_degree (Q x) _ _ (fun r _ => hp.bound (arg x r))
  · intro x z hz j hj
    rw [Polynomial.eval_prod]
    apply prod_eq_zero (mem_range.mpr hj)
    have g := spec (arg x j) z hz
    have fit : Controller.value (arg x j).2 % k x = j :=
      (congrArg (· % k x) (counter_value (hj.trans (room x)))).trans (Nat.mod_eq_of_lt hj)
    change (p (arg x j)).eval (z (Controller.value (arg x j).2 % k x)) = 0 at g
    rw [fit] at g
    exact g

#print axioms grid_coordinate
#print axioms grid_all
end
end Bridge.Workspace.Triangular.Fixed
