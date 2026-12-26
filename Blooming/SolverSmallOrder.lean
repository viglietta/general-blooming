import SolverSmallCombine

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

namespace Test
variable {ι : Type} {F G : (ι → ℝ) → ℝ}

theorem ge (p : Poly F) : Test (fun z => 0 ≤ F z) := by
  have a := p.comp (w:=fun v : (ι ⊕ Unit) → ℝ => fun i => v (.inl i)) (fun i => Poly.arg _)
  have b := (Poly.arg (ι:=ι ⊕ Unit) (.inr ())).sq
  apply (equal a b).project_witness.change
  intro z
  change (∃ y : Unit → ℝ, F z = (y ())^2) ↔ _
  exact ⟨fun ⟨y,h⟩ => h.symm ▸ sq_nonneg _,fun h => ⟨fun _ => Real.sqrt (F z),(Real.sq_sqrt h).symm⟩⟩

theorem neq_zero (p : Poly F) : Test (fun z => F z ≠ 0) := by
  have a := p.comp (w:=fun v : (ι ⊕ Unit) → ℝ => fun i => v (.inl i)) (fun i => Poly.arg _)
  have b := Poly.arg (ι:=ι ⊕ Unit) (.inr ())
  apply (equal (a.mul b) Poly.one).project_witness.change
  intro z
  change (∃ y : Unit → ℝ, F z * y () = 1) ↔ _
  exact ⟨fun ⟨y,h⟩ => left_ne_zero_of_mul_eq_one h,fun h => ⟨fun _ => (F z)⁻¹,mul_inv_cancel₀ h⟩⟩

theorem le (p : Poly F) (q : Poly G) : Test (fun z => F z ≤ G z) :=
  (ge (q.sub p)).change fun _ => sub_nonneg

theorem lt (p : Poly F) (q : Poly G) : Test (fun z => F z < G z) := by
  apply ((le p q).both (neq_zero (p.sub q))).change
  intro z
  rw [sub_ne_zero]
  exact lt_iff_le_and_ne.symm

#print axioms lt
end Test
end TriangleTree.SmallTest
