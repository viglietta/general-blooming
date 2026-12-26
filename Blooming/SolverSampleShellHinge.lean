import SolverSampleShellAround
import SolverSampleShellBasis
import DividerSpineAxis

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

namespace Grid
open SaddleKin (V coords Frame)
open FreeNet.Distributed.Twelve.Front (Sound inclination)
open FreeNet.Distributed.Twelve (Rail)
variable {r q : ℝ} {a c : V} (G : Base r a c)
    {d : SaddleKin.Side} {R : Rail r} (H : Sound d R)
    {n m : ℕ} {A : Polygon n} {C : Polygon m}
    {i : Fin (n+1)} (Z : Placement) (b : Bool)

def leaf (C : Polygon m) (q : ℝ) : Mounted m :=
  ⟨C,Attach.compose Z (insert (H.place q) b)⟩

theorem reflected (q : ℝ) (P : Point) :
    let X := H.sectionFrame.basis ((insert (H.place q) b).f P)
    (X.1,X.2.1) = inLeaf (inclination d R q) (-P.1) (sign b * P.2.2) := by
  let φ := inclination d R q
  let X := H.sectionFrame.basis ((insert (H.place q) b).f P)
  have h : inLeaf φ X.1 X.2.1 = (-P.1,sign b*P.2.2) :=
    congrArg (fun p : Point => (p.1,p.2.1)) (H.reflected q (orient b P))
  change (X.1,X.2.1) = inLeaf φ (-P.1) (sign b*P.2.2)
  exact (Joint.reverse_leaf φ X.1 X.2.1).symm.trans
    (congrArg (fun p : XY => inLeaf φ p.1 p.2) h)

theorem same_height (P : Point) :
    (Basis.view H.sectionFrame (insert G.slice.place b) P).2.1 = sign b * P.2.2 := by
  rw [Basis.view,H.height,← G.height]
  exact congrArg (fun Q : Point => Q.2.1) (inserted_read G.slice b P)

def firstAt (A : Polygon n) (i : Fin (n+1)) :=
  (Basis.view H.sectionFrame (insert G.slice.place b) (Basis.flat (A.p i))).1

theorem hinge (u : firstAt G H b A i = 0) (v : firstAt G H b A (i+1) = 0)
    (w : 0 ≤ firstAt G H b A (i-1)) (hc : Aligned C 0 true)
    (s : 2*|q| ≤ r^10)
    (pin : ∀ f, (G.support A Z b).pin i (xor (!b) f) = (leaf H Z b C q).pin 0 f) :
    (G.support A Z b).Register (leaf H Z b C q) i 0 b (!b) (inclination d R q) := by
  have h := initial_section (H.initial s)
  refine ⟨by linarith only [h.2.2],h.1,pin,?_⟩
  intro P Q e
  have l : (insert G.slice.place b).f P = (insert (H.place q) b).f Q := Z.injective e
  have k := Basis.section_read A i H.sectionFrame (insert G.slice.place b) b
    (same_height G H b) u v w P
  simp only [Basis.view,l] at k
  have g := k.trans (reflected H b q Q)
  change plane b (A.normal _ 0) P =
    inLeaf _ (plane b (C.normal _ 0) Q).1 (plane b (C.normal _ 0) Q).2
  simp only [hc.read,show sign true = -1 from rfl,neg_one_mul]
  exact g

#print axioms reflected
#print axioms hinge
end Grid
end TriangleTree.Book.Jacket
