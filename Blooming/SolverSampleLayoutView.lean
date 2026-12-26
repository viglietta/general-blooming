import SolverSampleLayoutValue
noncomputable section
namespace TriangleTree.Book.Clear.Order
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin (V Side coords)
open SaddleMount Crossing FanSample Deck Attach Balance.Zigzag
open scoped Classical
set_option maxHeartbeats 440000
set_option synthInstance.maxSize 512

namespace Layout
variable {n : ℕ} {d : Side}

open Comparisons Comparisons.Wing
open FanSample.Clip (Interval)
variable {I : SingleCut.Instance n} {r δ : ℝ}
    {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}
    {w : |δ| ≤ 3} {s : Interval} {l : A I → Interval} {t : B I → Interval} {u : ℕ → Pt}

namespace Axis
open SaddleKin (dot sub Q)
variable {a c p : V} {i : ℕ}

set_option maxRecDepth 4096

variable (I : SingleCut.Instance n) (S : Space r (Fintype.card (A I)))
    (T : Space r (Fintype.card (B I)))
    (m : Separated r (leftChain (K:=I) S))

theorem bevel_at {q : V} (b : Backbone r a c)
    (eq : q = trim a c (r^200))
    (f : Pt → ℝ) (k : ℝ) (e₁ : k = cut r a c)
    (e₂ : ∀ y, f (coords y) = depth a c y)
    (x y : Pt) (z : 4*k < f x)
    (e : y = coords (trim (trim (SaddleKin.point x) q (1/2)) a (1/4))) : k < f y := by
  have v := e₂ (SaddleKin.point x)
  change f x = _ at v
  have ineq : 4*cut r a c < depth a c (SaddleKin.point x) :=
    lt_of_eq_of_lt (congrArg (4*·) e₁.symm) (lt_of_lt_of_eq z v)
  have final := lip (p:=SaddleKin.point x) b ineq
  have h := congrArg (fun p => coords (trim (trim (SaddleKin.point x) p (1/2)) a (1/4))) eq
  exact lt_of_eq_of_lt e₁ (lt_of_lt_of_eq final
    ((e₂ _).symm.trans (congrArg f (e.trans h).symm)))

#print axioms bevel_at
end Axis
end Layout
end TriangleTree.Book.Clear.Order
