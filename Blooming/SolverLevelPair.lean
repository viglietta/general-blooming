import SolverLevelCode
import SolverTupleTest

namespace Bridge.Workspace.LevelCode
open Complexity FiniteDrawing.FiniteZero Thom
open Emit (ones)
noncomputable section

variable {X : Type} {s : X → Word} {a b : X → ℝ} {M N : X → ℕ} {g : X → Polar.Table}

private def pair {α : Type} (l r : α) (i : ℕ) := if i = 0 then l else r

private theorem values {L R : X → ℕ} (hL : Short s L) (hR : Short s R) :
    Polar.AxisValues (k:=fun _ => 2) s (fun x i => pair (L x) (R x) i.val) := by
  intro Y u x i ctx hi
  apply (Short.cond (hi.eq_bit (Short.const u 0)) (hL.lift x ctx) (hR.lift x ctx)).change
  intro y
  simp [pair]

set_option maxHeartbeats 500000 in
theorem mixed (A : LevelCode s a) (B : LevelCode s b)
    (hM : Short s M) (hN : Short s N) (hg : Walk.Entries s g) :
    ExactInt s (fun x => signed (Param.Bivariate (M x) (N x) (g x) (a x) (b x))) := by
  let P x (i : Fin 2) := pair (A.p x) (B.p x) i.val
  let d x (i : Fin 2) := pair (A.d x) (B.d x) i.val
  let j x (i : Fin 2) := pair (A.j x) (B.j x) i.val
  let z x := pair (a x) (b x)
  have hp : Companion.Family s P := by
    refine Companion.Family.ofFin (P:=P) (Short.const s 2) ?_
    intro Y u x i ctx hi
    convert PolyAccess.cond (hi.eq_bit (Short.const u 0)) (A.coeff.lift x ctx)
      (B.coeff.lift x ctx) using 1
    funext y
    simp [P,pair]
  have dp (x : X) (i : Fin 2) : natDegree (P x i) ≤ d x i := by
    by_cases h : i.val = 0
    · simpa only [↓reduceIte,P,d,pair,h] using A.bound x
    · simpa only [↓reduceIte,P,d,pair,h] using B.bound x
  have nz (x : X) (i : Fin 2) : P x i ≠ 0 := by
    by_cases h : i.val = 0
    · simpa only [↓reduceIte,P,pair,h] using A.nz x
    · simpa only [↓reduceIte,P,pair,h] using B.nz x
  have bd (x : X) (i : Fin 2) : natDegree (P x i) ≤ A.d x + B.d x := by
    apply (dp x i).trans
    unfold d pair
    split <;> omega
  have spec (x : X) (i : Fin 2) : HasLabel (d x i) (P x i) (j x i) (z x i.val) := by
    by_cases h : i.val = 0
    · simpa only [↓reduceIte,P,d,j,z,pair,h] using A.spec x
    · simpa only [↓reduceIte,P,d,j,z,pair,h] using B.spec x
  have out := Polar.tuple_bivariate (k:=fun _ => 2) (i:=fun _ => 0) (j:=fun _ => 1) (P:=P) (z:=z) (d:=d) (b:=j) (g:=g)
    (Space.unaryConst s 2) (A.degree.add B.degree) hp (values A.degree B.degree)
    dp nz bd (values A.slot B.slot) spec hM hN hg (Short.const s 0) (Short.const s 1)
    (fun _ => by decide) (fun _ => by decide)
  simpa only [z,pair,↓reduceIte,one_ne_zero] using out

#print axioms mixed
end
end Bridge.Workspace.LevelCode
