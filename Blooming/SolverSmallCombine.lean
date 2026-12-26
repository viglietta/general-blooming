import SolverSmallTest

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

variable {ι κ : Type} {P Q : (ι → ℝ) → Prop}

namespace Test
theorem change (p : Test P) (e : ∀ z, P z ↔ Q z) : Test Q :=
  (funext fun z => propext (e z)) ▸ p

theorem combine (p : Test P) (q : Test Q) (op : ℝ → ℝ → ℝ)
    (c : ∀ {J : Type} {u v : (J → ℝ) → ℝ}, Poly u → Poly v → Poly (fun z => op (u z) (v z))) :
    ∃ (K L : Type) (_ : Finite K) (_ : Finite L) (f : (ι → ℝ) → (K → ℝ) → ℝ)
      (g : (ι → ℝ) → (L → ℝ) → ℝ), (∀ z, P z ↔ ∃ w, f z w = 0) ∧
      (∀ z, Q z ↔ ∃ w, g z w = 0) ∧
      Test (fun z => ∃ w u, op (f z w) (g z u) = 0) := by
  obtain ⟨K,a,f,h,b⟩ := p
  obtain ⟨L,d,g,j,e⟩ := q
  let v := fun (x : (ι ⊕ (K ⊕ L)) → ℝ) =>
    Sum.elim (fun i => x (.inl i)) (fun i => x (.inr (.inl i)))
  let w := fun (x : (ι ⊕ (K ⊕ L)) → ℝ) =>
    Sum.elim (fun i => x (.inl i)) (fun i => x (.inr (.inr i)))

  refine ⟨K,L,a,d,fun z y => f (Sum.elim z y),fun z y => g (Sum.elim z y),b,e,
    K ⊕ L,inferInstance,fun x => op (f (v x)) (g (w x)),
    c (h.comp (w:=v) ?_) (j.comp (w:=w) ?_),?_⟩
  · rintro (i|i) <;> exact Poly.arg _
  · rintro (i|i) <;> exact Poly.arg _
  intro z
  exact ⟨fun ⟨r,s,k⟩ => ⟨Sum.elim r s,k⟩,
    fun ⟨y,k⟩ => ⟨y ∘ Sum.inl,y ∘ Sum.inr,k⟩⟩

theorem both (p : Test P) (q : Test Q) : Test (fun z => P z ∧ Q z) := by
  obtain ⟨K,L,_,_,f,g,h,j,c⟩ := p.combine q (fun a b => a^2 + b^2)
    (fun u v => u.sq.add v.sq)
  apply c.change
  intro z
  rw [h,j]
  constructor
  · rintro ⟨r,s,e⟩
    exact ⟨⟨r,by nlinarith [sq_nonneg (g z s)]⟩,s,by nlinarith [sq_nonneg (f z r)]⟩
  rintro ⟨⟨r,a⟩,s,b⟩
  exact ⟨r,s,by simp [a,b]⟩

theorem either (p : Test P) (q : Test Q) : Test (fun z => P z ∨ Q z) := by
  obtain ⟨K,L,_,_,f,g,h,j,c⟩ := p.combine q (· * ·) (fun u v => u.mul v)
  apply c.change
  intro z
  rw [h,j]
  constructor
  · rintro ⟨r,s,e⟩
    exact (mul_eq_zero.mp e).imp (fun a => ⟨r,a⟩) (fun a => ⟨s,a⟩)
  rintro (⟨r,a⟩|⟨s,b⟩)
  · exact ⟨r,fun _ => 0,by rw [a,zero_mul]⟩
  exact ⟨fun _ => 0,s,by rw [b,mul_zero]⟩

#print axioms both
#print axioms either
end Test
end TriangleTree.SmallTest
