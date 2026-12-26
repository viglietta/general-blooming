import SolverSampleShellZip
import SolverSampleShellBeats

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

structure Mounted (n : ℕ) where
  shape : Polygon n
  E : Placement

namespace Mounted
open Polygon Joint
variable {n m : ℕ} (A : Mounted n) (C : Mounted m)
  (u : Fin (n+1)) (v : Fin (m+1)) (b rev : Bool)

def vertex := A.E.f ((A.shape.p u).1,(A.shape.p u).2,0)

def pin (f : Bool) := A.vertex (if f then u+1 else u)

def add (h : A.shape.Fits μ) (s : Fin (n+1) → ℝ) (z : Bounded μ s) :=
  build h s z A.E

structure Register (φ : ℝ) : Prop where
  sine : 0 < Real.sin φ
  back : -(19/100) ≤ Real.cos φ
  tips : ∀ f, A.pin u (xor rev f) = C.pin v f
  sections : ∀ P Q, A.E.f P = C.E.f Q →
    plane b (A.shape.normal u 0) P =
      inLeaf φ (plane b (C.shape.normal v 0) Q).1 (plane b (C.shape.normal v 0) Q).2

variable {A C u v b rev} {s : Fin (n+1) → ℝ} {t : Fin (m+1) → ℝ}
  {x : A.shape.Fits μ} {y : C.shape.Fits μ}
  {h : Bounded μ s} {g : Bounded μ t}

theorem base :
    (A.add x s h).E.f (tip (A.add x s h) u b 0) = A.pin u b := by
  unfold tip add
  rw [front]
  cases b <;> simp [build,placed,endVal,mix3,pin,vertex]

theorem Register.joint (l : A.Register C u v b rev φ)
    (r : Aperture μ φ)
    (d : Spread.Matched (A.shape.sides s) (C.shape.sides t) u v b rev (offset μ φ)) :
    Joint (A.add x s h).E (C.add y t g).E
      ((A.add x s h).K u) ((C.add y t g).K v) μ φ b := by
  obtain ⟨_,_,a,c⟩ := d false
  exact ⟨r,a.1,c.1,l.sections⟩

theorem Register.zip (l : A.Register C u v b rev φ)
    (r : Aperture μ φ)
    (d : Spread.Matched (A.shape.sides s) (C.shape.sides t) u v b rev (offset μ φ))
    (p z : ℝ) :
    Block.mark (A.add x s h) u p z = Block.mark (C.add y t g) v (parameter rev p) z := by
  refine Joint.seam (A:=A.add x s h) (C:=C.add y t g) (i:=u) (j:=v)
    (l.joint r d) d ?_ p z
  intro f
  rw [base,base]
  exact l.tips f

theorem Register.meet (l : A.Register C u v b rev φ)
    (r : Aperture μ φ)
    (d : Spread.Matched (A.shape.sides s) (C.shape.sides t) u v b rev (offset μ φ)) :
    Block.solid (A.add x s h) ∩ Block.solid (C.add y t g) ⊆ Block.wall (A.add x s h) u :=
  Joint.contact (A:=A.add x s h) (C:=C.add y t g) (i:=u) (j:=v) (l.joint r d)

#print axioms Register.zip
#print axioms Register.meet
end Mounted
end TriangleTree.Book.Jacket
