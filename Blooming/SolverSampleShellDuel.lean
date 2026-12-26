import SolverSampleShellBeats
import SolverSampleShellRoom
import SolverSampleShellLinked

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

namespace Station
open Set
variable {U V : Station μ}

def Live (U : Station μ) := ∃ P, U.contains P

def Pairing (U V : Station μ) := Beats U V ∧ Beats V U

theorem Pairing.symm (g : Pairing U V) : Pairing V U := ⟨g.2,g.1⟩

theorem local_pair {n : ℕ} (M : Profile n μ) (B : Option (Fin (n+1)))
    {l r : Slot (Fin (n+1))}
    (p : Live ⟨_,M,B,l⟩) (q : Live ⟨_,M,B,r⟩) (ne : l ≠ r) :
    Pairing ⟨_,M,B,l⟩ ⟨_,M,B,r⟩ := by
  obtain ⟨_,a⟩ := p
  obtain ⟨_,d⟩ := q
  exact ⟨same a d ne,same d a ne.symm⟩

theorem adjacent {i : Fin (U.n+1)} {j : Fin (V.n+1)}
    (p : Live U) (q : Live V)
    (g : Joint U.M.E V.M.E (U.M.K i) (V.M.K j) μ φ b)
    (a : compatible U.M.K μ i b U.tag)
    (d : compatible V.M.K μ j b V.tag) : Pairing U V := by
  obtain ⟨_,x⟩ := p
  obtain ⟨_,y⟩ := q
  exact ⟨neighbor g a d x,neighbor g.reverse d a y⟩

theorem unit_arm (p : U.contains P) : U.arm P ≤ 1 := by
  have h := Part.cell p
  unfold arm
  rcases U.tag with _|⟨b,i⟩
  · exact zero_le_one
  exact (cross_cell b h).1.2

theorem distance (h : ∀ P Q u, U.contains P → V.contains Q → u ∈ Icc (0:ℝ) 1 →
    SaddleShell.radius μ ≤ dist (U.atTime P u) (V.atTime Q u)) : Beats U V := by
  have b := SaddleShell.radius_pos U.M.F.small.1
  refine ⟨_,b,?_⟩
  intro P Q u p q z
  exact (mul_le_of_le_one_right (mul_nonneg b.le (Part.nonneg p)) z.2).trans
    ((mul_le_of_le_one_right b.le (unit_arm p)).trans (h P Q u p q ⟨z.1.le,z.2⟩))

def CloseTo {n : ℕ} (U : Station μ) (A : Mounted n) :=
  ∀ P u, U.contains P → u ∈ Icc (0:ℝ) 1 →
    ∃ Q ∈ A.sheet, dist (U.atTime P u) Q ≤ 11*SaddleShell.radius μ

theorem away {n m : ℕ} {A : Mounted n} {C : Mounted m}
    (p : CloseTo U A) (q : CloseTo V C) (z : Mounted.Gap A C μ) : Pairing U V := by
  refine ⟨distance (fun X Y u x y e => z.restrict (p X u x e) (q Y u y e)),distance ?_⟩
  intro Y X u y x e
  rw [dist_comm]
  exact z.restrict (p X u x e) (q Y u y e)

theorem nearby {n : ℕ} {A : Mounted n} {s : Fin (n+1) → ℝ}
    {x : A.shape.Fits μ} {h : Polygon.Bounded μ s}
    {B : Option (Fin (n+1))} {l : Slot (Fin (n+1))} :
    CloseTo ⟨_,A.add x s h,B,l⟩ A :=
  fun _ _ p d => Mounted.swing_tube (x:=x) (h:=h) (B:=B) (m:=l) p d

#print axioms away
#print axioms adjacent
#print axioms local_pair
end Station
end TriangleTree.Book.Jacket
