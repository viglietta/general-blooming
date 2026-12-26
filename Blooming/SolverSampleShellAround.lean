import SolverSampleShellGrid
import SolverSampleShellOptics
import SolverBookGlide

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

namespace Grid.Base
open SaddleKin (V coords)
open Real
variable {r : ℝ} {a c : V} (G : Base r a c)
    {n m : ℕ} {L : Polygon n} {R : Polygon m}
    {i : Fin (n+1)} {j : Fin (m+1)}

def support (A : Polygon n) (H : Placement) (b : Bool) : Mounted n :=
  ⟨A,Attach.compose H (insert G.slice.place b)⟩

def left (A : Polygon n) (φ : ℝ) := G.support A (Clear.opened G.back φ) true
def right (A : Polygon m) := G.support A Clear.unaltered false

theorem opened (φ : ℝ) (P : Point) :
    let X := G.frame.basis ((Clear.opened G.back φ).f P)
    let Y := G.frame.basis P
    (X.1,X.2.1) = inLeaf φ Y.1 (-Y.2.1) :=
  Basis.section_plane G.frame φ P

theorem right_read (R : Polygon m) (P : Point) :
    G.frame.basis ((G.right R).E.f P) = (P.1,P.2.2,P.2.1) := by
  have e := inserted_read G.slice false P
  rw [show sign false = 1 from rfl,one_mul] at e
  exact e

theorem left_read (L : Polygon n) (φ : ℝ) (P : Point) :
    let X := G.frame.basis ((G.left L φ).E.f P)
    (X.1,X.2.1) = inLeaf φ P.1 P.2.2 := by
  have e := G.opened φ ((insert G.slice.place true).f P)
  have z : G.frame.basis ((insert G.slice.place true).f P) = (P.1,sign true*P.2.2,P.2.1) :=
    inserted_read G.slice true P
  simp only [z,show sign true = -1 from rfl,neg_one_mul,neg_neg] at e
  exact e

theorem links (l : Aligned L i false) (w : Aligned R j false)
    (h : 0 < φ) (k : φ ≤ π/2)
    (pin : ∀ f, (G.right R).pin j (xor true f) = (G.left L φ).pin i f) :
    (G.right R).Register (G.left L φ) j i false true φ := by
  refine ⟨sin_pos_of_pos_of_lt_pi h (by linarith [pi_pos]),
    le_trans (by norm_num) (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],k⟩),pin,?_⟩
  intro P Q e
  have z := G.left_read L φ Q
  simp only [← e,G.right_read] at z
  change plane false (R.normal _ 0) P =
    inLeaf φ (plane false (L.normal _ 0) Q).1 (plane false (L.normal _ 0) Q).2
  simpa only [w.read,l.read,show sign false = 1 from rfl,one_mul] using z

#print axioms links
end Grid.Base
end TriangleTree.Book.Jacket
