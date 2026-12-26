import SolverSmallHull

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

open SaddleShell (Point)
open TriangleTree.Deform (place total)
variable {ι J : Type} [Fintype J]

theorem VectorPoly.subst {κ : Type} {p : (ι → ℝ) → Point}
    (e : VectorPoly p) {v : (κ → ℝ) → ι → ℝ} (h : ∀ i, Poly (fun z => v z i)) :
    VectorPoly (fun z => p (v z)) := fun a => (e a).comp (w:=v) h

theorem close_test {p q : (ι → ℝ) → J → Point} {t : (ι → ℝ) → ℝ}
    {u : (ι → ℝ) → Bool × J → ℝ}
    (a : ∀ j, VectorPoly (fun z => p z j)) (b : ∀ j, VectorPoly (fun z => q z j))
    (c : Poly t) (k : ∀ d j, Poly (fun z => u z (d,j))) :
    Test (fun z => closeWeights (p z) (q z) (t z) (u z)) := by
  have A := weighted (u:=fun x j => u x (false,j)) (p:=p) (k false) a
  have B := weighted (u:=fun x j => u x (true,j)) (p:=q) (k true) b
  unfold closeWeights
  exact (good_test (u:=fun x j => u x (false,j)) (k false)).both
    ((good_test (u:=fun x j => u x (true,j)) (k true)).both
      (distance (x:=fun z => place (p z) (fun j => u z (false,j)))
        (y:=fun z => place (q z) (fun j => u z (true,j))) A B c))

theorem near_test {p q : (ι → ℝ) → J → Point} {t : (ι → ℝ) → ℝ}
    (a : ∀ j, VectorPoly (fun z => p z j)) (b : ∀ j, VectorPoly (fun z => q z j))
    (c : Poly t) : Test (fun z => Near (p z) (q z) (t z)) := by
  let v := fun (x : (ι ⊕ (Bool × J)) → ℝ) (i : ι) => x (.inl i)
  let u := fun (x : (ι ⊕ (Bool × J)) → ℝ) (i : Bool × J) => x (.inr i)
  have hv (i : ι) : Poly (fun x => v x i) := Poly.arg _
  have hu (d : Bool) (i : J) : Poly (fun x => u x (d,i)) := Poly.arg _
  have h := close_test (p:=fun z => p (v z)) (q:=fun z => q (v z)) (u:=u)
    (fun j => (a j).subst (v:=v) hv) (fun j => (b j).subst (v:=v) hv)
    (c.comp (w:=v) hv) hu
  simp only [near_iff]
  exact Test.project_witness (ι:=ι) (κ:=Bool × J) h

#print axioms close_test
#print axioms near_test

end TriangleTree.SmallTest
