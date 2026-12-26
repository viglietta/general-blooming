import SolverScaleFamily
import SolverCompanionGuard
import SolverAxisFamily

namespace Bridge.Workspace.ScaleFamily
open Complexity FiniteDrawing.FiniteZero.Thom Finset
open Param (AxisAccess)

variable {X : Type} {s : X → Word} {M N D n : X → ℕ} {C : X → ℤ}
  {g : X → Polar.Table} {G : ∀ x, Fin (n x) → Polar.Table}

theorem d_space (hM : Short s M) (hN : Short s N) (hg : Walk.Entries s g) :
    Short s (fun x => d (M x) (N x) (g x)) := by
  apply IntFamily.last (d:=fun x => marker (M x) (g x)) _ hN
  intro Y u x b ctx hb
  have row : IntFamily u (fun y => g (x y) (b y)) := by
    intro Z v y j hy hj
    exact hg (x ∘ y) (ctx.lift y hy) (hb.lift y hy) hj
  have k := IntFamily.last (d:=fun y => g (x y) (b y)) row (hM.lift x ctx)
  exact row id (Space.id u) k

theorem lead_space (hM : Short s M) (hN : Short s N) (hg : Walk.Entries s g) :
    PolyAccess s (fun x => lead (M x) (N x) (g x)) :=
  ScaleAxes.input hM hg id (Space.id s) (d_space hM hN hg)

theorem scalar_space (hC : ExactInt s C) : PolyAccess s (fun x => scalar (C x)) := by
  apply PolyAccess.ofCoeffs (Short.const s 0)
  intro Y u x j ctx _
  exact hC.lift x ctx

theorem fin_prod {p : ∀ x, Fin (n x) → Poly} (hn : Short s n) (hp : Companion.Family s p) :
    PolyAccess s (fun x => ∏ i, p x i) := by
  have a := PolyFamily.prod (F:=fun x => Companion.extend (p x)) hp hn
  convert a using 1
  funext x
  rw [← Fin.prod_univ_eq_prod_range]
  simp [Companion.extend]

theorem heads (hn : Short s n) (hM : Short s M) (hN : Short s N) (hG : AxisAccess s G) :
    Companion.Family s (fun x i => lead (M x) (N x) (G x i)) := by
  apply Companion.Family.ofFin hn
  intro Y u x i ctx hi
  exact lead_space (hM.lift x ctx) (hN.lift x ctx) (hG x i ctx hi)

theorem A_space (hn : Short s n) (hM : Short s M) (hN : Short s N)
    (hC : ExactInt s C) (hG : AxisAccess s G) :
    PolyAccess s (fun x => A (M x) (N x) (C x) (G x)) :=
  (scalar_space hC).mul (fin_prod (p:=fun x i => lead (M x) (N x) (G x i))
    hn (heads hn hM hN hG))

theorem R_space (hn : Short s n) (hM : Short s M) (hN : Short s N)
    (hC : ExactInt s C) (hG : AxisAccess s G) :
    Companion.Family s (fun x => R (M x) (N x) (C x) (G x)) := by
  apply Companion.Family.ofFin hn
  intro Y u x i ctx hi
  refine (scalar_space (hC.lift x ctx)).mul (fin_prod
    (p:=fun y j => if j = i y then 1 else lead (M (x y)) (N (x y)) (G (x y) j))
    (hn.lift x ctx) ?_)
  apply Companion.Family.ofFin (hn.lift x ctx)
  intro Z v y j hy hj
  have ctx' := ctx.lift y hy
  have head := lead_space (g:=fun z => G (x (y z)) (j z)) (hM.lift (x ∘ y) ctx') (hN.lift (x ∘ y) ctx')
    (hG (x ∘ y) j ctx' hj)
  have compare := hj.eq_bit (hi.lift y hy)
  simpa only [Function.comp_apply,Fin.ext_iff,decide_eq_true_eq] using
    PolyAccess.cond compare (PolyAccess.one v) head

end Bridge.Workspace.ScaleFamily
