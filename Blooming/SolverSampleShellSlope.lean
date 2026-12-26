import SolverSampleShellNormal
import SolverSampleShellContact
import SolverSampleLayoutPlane

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

namespace Grid
open SaddleKin (V dot sm sub coords)
open Attach Attach.Backbone
open Clear.Order.Layout.Axis (depth cut)
open TriangleTree.Blade (source source_spec)
open SaddlePolygon.Ortho (Iso d2 mix)
variable {r : ℝ} {a c : V}

theorem at_next (m : ℕ) :
    ((Spread.link m)+1).val = 2*m+3 := by
  have u : Spread.link m ≠ Fin.last (2*m+3) := by
    intro h
    have e := congrArg Fin.val h
    change 2*m+2 = 2*m+3 at e
    omega
  rw [Fin.val_add_one,ite_eq_right u]
  rfl

theorem below {m : ℕ} {i : Fin (2*m+3+1)}
    (x : i ≠ Spread.link m) (y : i ≠ Spread.link m + 1) :
    i.val < 2*m+2 := by
  have a : i.val ≠ 2*m+2 := fun e => x (Fin.ext e)
  have b : i.val ≠ 2*m+3 := fun e => y (Fin.ext (e.trans (at_next m).symm))
  omega

namespace Base
variable {n : ℕ} (G : Base r a c) (A : Polygon (2*n+3)) (p : ℕ → Point)
    (v : ∀ j, (G.right A).vertex j = p j.val)
    (l : ∀ i < 2*n+2, cut r a c ≤ depth a c (SaddleKin.point (p i)))
    (e : depth a c (SaddleKin.point (p (2*n+2))) = cut r a c/2 ∧
      depth a c (SaddleKin.point (p (2*n+3))) = cut r a c/2)

include v in
theorem back_at (j) :
    (A.p j).2 = depth a c (SaddleKin.point (p j.val)) / span a c := by
  rw [← v]
  have x := G.right_read A ((A.p j).1,(A.p j).2,0)
  exact (congrArg (fun Q : Point => Q.2.2) x.symm).trans (G.coordinate _)

include v l e in
theorem at_axis (P : Point) :
    line (A.normal (Spread.link n) 0) (source (G.right A).E P) =
    cut r a c / 2 / span a c - depth a c (SaddleKin.point P) / span a c := by
  rw [← G.measured A P]
  apply normal_at
  · rw [G.back_at A p v,show (Spread.link n).val = 2*n+2 from rfl,e.1]
  · rw [G.back_at A p v,at_next,e.2]
  rw [G.back_at A p v]
  exact div_le_div_of_nonneg_right ((half_le_self (Clear.Order.Layout.Axis.spare G.back).1.le).trans
    (l _ (below (A.prior _) (A.separate _)))) G.back.positive.le

include v l e in
theorem far_axis (P : Point) (h : cut r a c ≤ depth a c (SaddleKin.point P)) :
    line (A.normal (Spread.link n) 0) (source (G.right A).E P) ≤ -(r^200) := by
  rw [G.at_axis A p v l e P,← sub_div]
  apply le_trans _ (neg_le_neg (scaled G.back))
  rw [← neg_div]
  exact div_le_div_of_nonneg_right (by linarith only [h]) G.back.positive.le

#print axioms far_axis
end Base
end Grid
end TriangleTree.Book.Jacket
