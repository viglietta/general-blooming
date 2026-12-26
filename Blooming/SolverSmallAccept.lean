import SolverSmallLinear
import SolverSmallFees

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

open Complexity FreeNet.Distributed.Twelve.ShellScale.Code
variable {X : Type} {s : X → Word} {f : X → ℝ}

open Book.Development
variable {A D B M c g d : X → ℝ} {n : X → ℕ}

def Accept (A D B M c g d : ℝ) (n : ℕ) (δ : ℝ) :=
  2*δ ≤ B ∧ angleFee A D B δ < 1 ∧ Tolerance.cost A D B δ n ≤ d/48 ∧
    δ * (2/g) ≤ 1 ∧ 0 < (1-δ*(2/g))*c - 2*(δ*(2/g))*M - 2*speedFee A D B δ M

theorem release_read (a : Scalar s A) (u : Scalar s D) (b : Scalar s B) (m : Scalar s M)
    (l : Scalar s c) (k : Scalar s g) :
    Scalar s (fun x => release_rate (A x) (D x) (B x) (M x) (c x) (g x)) := by
  have z := Scalar.numeral s 2
  have y := z.div k
  exact ((y.mul l).add ((z.mul y).mul m)).add (z.mul (speed_read a u b m))

theorem accept (a : Scalar s A) (u : Scalar s D) (b : Scalar s B) (m : Scalar s M)
    (l : Scalar s c) (k : Scalar s g) (e : Scalar s d) (w : Count s n)
    (bp : ∀ x, 0 < B x) (cp : ∀ x, 0 < c x) (dp : ∀ x, 0 < d x) :
    Safe s (fun x => Accept (A x) (D x) (B x) (M x) (c x) (g x) (d x) (n x)) := by
  have h := Safe.linear (Scalar.numeral s 2) b bp
  have i := Safe.linear (angle_read a u b) (Scalar.one s) (fun _ => one_pos)
  have j := Safe.linear (shift_read a u b w) (e.div (Scalar.numeral s 48))
    (fun x => div_pos (dp x) (by norm_num))
  have r := Safe.linear ((Scalar.numeral s 2).div k) (Scalar.one s) (fun _ => one_pos)
  have v := Safe.linear (release_read a u b m l k) l cp
  apply (h.and (i.and (j.and (r.and v)))).imp
  rintro x δ _ ⟨hb,hi,hj,hr,hv⟩
  unfold Accept
  rw [angle_linear,shift_linear,speed_linear,mul_comm 2 δ]
  exact ⟨hb.le,hi,hj.le,hr.le,sub_pos.mpr hv⟩

#print axioms accept

end TriangleTree.SmallTest
