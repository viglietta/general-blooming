import SolverSmallPoly

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

variable {ι κ μ : Type}

def Test (P : (ι → ℝ) → Prop) : Prop :=
  ∃ J : Type, Finite J ∧ ∃ F : ((ι ⊕ J) → ℝ) → ℝ, Poly F ∧
    ∀ z, P z ↔ ∃ w, F (Sum.elim z w) = 0

namespace Test
variable {P Q : (ι → ℝ) → Prop} {F G : (ι → ℝ) → ℝ}

theorem eqn (p : Poly F) : Test (fun z => F z = 0) := by
  let v : ((ι ⊕ Empty) → ℝ) → ι → ℝ := fun x i => x (.inl i)
  exact ⟨Empty,inferInstance,fun x => F (v x),
    p.comp (w:=v) (fun i => Poly.arg _),fun _ =>
      ⟨fun a => ⟨fun _ => 0,a⟩,fun ⟨_,a⟩ => a⟩⟩

theorem equal (p : Poly F) (q : Poly G) : Test (fun z => F z = G z) := by
  simpa only [sub_eq_zero] using eqn (p.sub q)

theorem substitute {v : (κ → ℝ) → ι → ℝ} (p : Test P)
    (h : ∀ i, Poly (fun z => v z i)) : Test (fun z => P (v z)) := by
  obtain ⟨J,fin,f,d,t⟩ := p
  let w : ((κ ⊕ J) → ℝ) → (ι ⊕ J) → ℝ := fun x =>
    Sum.elim (v (fun j => x (.inl j))) (fun j => x (.inr j))
  refine ⟨J,fin,fun x => f (w x),d.comp (w:=w) ?_,fun z => t _⟩
  rintro (i|j)
  · exact (h i).comp (w:=fun (x : (κ ⊕ J) → ℝ) l => x (.inl l)) (fun _ => Poly.arg _)
  exact Poly.arg _

theorem project_witness [Finite κ] {P : ((ι ⊕ κ) → ℝ) → Prop} (p : Test P) :
    Test (fun z => ∃ y, P (Sum.elim z y)) := by
  obtain ⟨J,fin,f,g,h⟩ := p
  let v := Equiv.sumAssoc ι κ J
  let w : ((ι ⊕ (κ ⊕ J)) → ℝ) → ((ι ⊕ κ) ⊕ J) → ℝ := fun x i => x (v i)
  refine ⟨κ ⊕ J,inferInstance,fun x => f (w x),
    g.comp (w:=w) (fun i => Poly.arg _),?_⟩
  intro z
  have e (y : (κ ⊕ J) → ℝ) :
      w (Sum.elim z y) = Sum.elim (Sum.elim z (y ∘ Sum.inl)) (y ∘ Sum.inr) := by
    funext i; rcases i with (i|i)|i <;> rfl
  constructor
  · rintro ⟨y,a⟩
    obtain ⟨u,b⟩ := (h _).mp a
    refine ⟨Sum.elim y u,?_⟩
    change f (w _) = 0
    rw [e]
    exact b
  rintro ⟨y,a⟩
  change f (w _) = 0 at a
  rw [e] at a
  exact ⟨_,(h _).mpr ⟨_,a⟩⟩

#print axioms project_witness
#print axioms substitute
end Test
end TriangleTree.SmallTest
