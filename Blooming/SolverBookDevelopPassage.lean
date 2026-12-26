import SolverBookDevelopMotion
import SolverBookDevelopFrame
import SolverBookReleaseLift
import SolverBookAddressOutput

noncomputable section
namespace TriangleTree.Book.Development
open Growth (Rooted Patch)
open FreeNet (Spin turnAt)
open SaddleKin (point coords V)
open SaddleShell (Placement Point)
open Blade.Joint (chain chain_eq shadow shadow_eq rotation chain_cont ContinuousAtPoints)
open Crossing (transport)
open scoped Classical
set_option maxHeartbeats 195000
set_option synthInstance.maxSize 512
variable {ι α : Type} {T : Rooted ι} {P : Patch ι α} {i j : ι}

open Deform (Slow Gap)
open Blade.Joint.Error (Close)
open SaddleShell (ContactPolicy)
variable [Fintype α] {U : Type} [TopologicalSpace U]
    {L K : Linkage P.toRooted} {p q : α → Point} {f : ι → Face}
    {Q : ι → U → Placement} {s t : U} {tag : α → ι}
    {C : Clock s t} {A D B δ : ℝ}

def Distinct (P : Patch ι α) (tag : α → ι) (p : α → Point)
    (Q : ι → U → Placement) (x : U) (d : ℝ) :=
  Gap (Set.range P.corners) (Drive.positions (fun i => Q i x) tag p) d

def Clears (P : Patch ι α) (L : Linkage P.toRooted) (Q : ι → U → Placement)
    (C : Clock s t) (p q : α → Point) (tag : α → ι) (A D B δ : ℝ) (x : U) :=
  (∃ d : ℝ, 0 < d ∧ Distinct P tag p Q x d ∧
    ∀ j, Tolerance.cost A D B δ (descend P.toRooted (tag j)).length ≤ d/8) ∨
  (∃ M u c v : ℝ, C.value x = 0 ∧ Nonempty (Release L Q x M u) ∧
    0 ≤ v ∧ v ≤ 1 ∧ Slow (Set.range P.corners) p q v ∧
    Distinct P tag p Q x (c*u) ∧
    (∀ j, dist ((Q (tag j) x).f (p j)) (p j) ≤ M*u) ∧
    0 < ((1-v)*c - 2*v*M - 2*speedFee A D B δ M)*u)

theorem positive {R : Drive L s} (e : R.Follows Q)
    (h : Tolerance L K A D B δ) (a : R.Nearby K t (angleFee A D B δ))
    (w : ∀ i, Close (p i) B) (m : ∀ i, dist (q i) (p i) ≤ δ)
    {x : U} (k : Clears P L Q C p q tag A D B δ x) :
    ∃ d, 0 < d ∧ Gap (Set.range P.corners)
      (Marked.atTime (R.changed K C a) tag q x) d := by
  rcases k with ⟨d,l,z,b⟩|⟨M,u,c,v,j,⟨r⟩,l,z,g,b,f,y⟩
  · refine ⟨d/2/2,by positivity,?_⟩
    have y := Drive.rooted_gap (tag:=tag) (x:=x) e p z
    refine y.survives ?_
    intro i
    exact (h.displacement C a x (tag i) (w i) (m i) le_rfl).trans
      ((b i).trans_eq (by ring))
  exact ⟨_,y,Drive.lifting e C a j r h w m l z g b f⟩

variable [PreconnectedSpace U]
theorem strict_bloom (h : Tolerance L K A D B δ)
    (course : Course L s Q) (flat : Drive.Flat L Q t) (sm : angleFee A D B δ < 1)
    (w : ∀ i, Close (p i) B) (m : ∀ i, dist (q i) (p i) ≤ δ)
    (marks : Marked P K q tag f) (X : ℝ → U) (u : Continuous X)
    (i : X 0 = s) (j : X 4 = t)
    (safe : ∀ y : ℝ, 0 < y → y ≤ 4 → Clears P L Q C p q tag A D B δ (X y))
    (r : ContactPolicy) (b : Bool) :
    ExplicitFile.feasible (Output.data f (Address.terminal K f)) r b := by
  obtain ⟨R,e⟩ := course.extract
  have a := h.nearby e flat sm
  have z : Trace (P:=P) (R.changed K C a) q tag f (Address.terminal K f) X := by
    refine ⟨marks,u,i,?_,fun y l o => positive e h a w m (safe y l o)⟩
    intro l
    rw [j]
    simp only [Address.terminal,transport,R.developed K C a]
  exact z.feasible r b

#print axioms positive
#print axioms strict_bloom
end TriangleTree.Book.Development
