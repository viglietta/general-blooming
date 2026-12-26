import SolverFanBridgeMachine

noncomputable section
namespace TriangleTree.SmallTest
open scoped Classical
open Complexity FreeNet.Distributed.Twelve.ShellScale.Code
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FiniteDrawing.Compile.Serial (Computes)
open SaddleShell (Point ContactPolicy Placement)
open Book Book.Jacket Book.Development Book.Development.Address Book.BridgeMotion
open Growth.Cover (Skin net)
open Bridge FiniteDrawing
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 260000

open Blade.Joint (Corner starts)
open Deform (Gap)
open Growth.Cover (hinges)
open Relation
open FanSample.Deck (vertices)
open Output (data)
variable {n : ℕ} {I : SingleCut.Instance n} {q : Casing.Site I → Point}
    {f g : Skin I → Face} {D : Type}

namespace Drawing

def stops (F : FiniteDrawing.Data D) (i : D) : Set Point := Prod.snd '' (↑(F i) : Set (Point × Point))

def outline (F : FiniteDrawing.Data D) (i : D) := convexHull ℝ (stops F i)

def adjacent (F : FiniteDrawing.Data D) (i j : D) := i ≠ j ∧ Growth.edge (outline F i) (outline F j)

def attached (F : FiniteDrawing.Data D) (p : Point × Point) (i j : D) :=
  adjacent F i j ∧ p ∈ F i ∧ p ∈ F j

theorem record {f g : D → Face} (i : D) (p : Point × Point) :
    p ∈ data f g i ↔ ∃ v : Corner, (v.get (f i),v.get (g i)) = p := by
  simp only [data,Output.row,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨.apex,rfl⟩
    · exact ⟨.lo,rfl⟩
    exact ⟨.hi,rfl⟩
  rintro ⟨v,rfl⟩
  cases v <;> simp [Corner.get]

theorem stop_eq {f g : D → Face} (i : D) :
    stops (data f g) i = vertices (g i) := by
  ext z
  simp [stops,data,Output.row,vertices]

theorem adj_eq : adjacent (data f g) = physical g := by
  funext i j
  simp only [adjacent,outline,stop_eq,physical,closedTriangle]

theorem at_corner (b : Reader.Rows (chart I) (q ∘ Casing.sew I) f)
    (i : Skin I) {k : Casing.Cut I} (h : k ∈ Set.range (Casing.cutIDs I i)) :
    (q (Casing.sew I k),landing b k) ∈ data f (Book.Development.Address.terminal b.linkage f) i := by
  obtain ⟨v,rfl⟩ := h
  exact (record _ _).mpr ⟨v,Prod.ext (b.reads _ _) (b.developed _ _)⟩

theorem at_end (b : Reader.Rows (chart I) (q ∘ Casing.sew I) f)
    (i : Skin I) {p : Point × Point}
    (h : p ∈ data f (Book.Development.Address.terminal b.linkage f) i) :
    ∃ k ∈ Set.range (Casing.cutIDs I i), (q (Casing.sew I k),landing b k) = p := by
  obtain ⟨v,rfl⟩ := (record _ _).mp h
  exact ⟨_,⟨v,rfl⟩,Prod.ext (b.reads _ _).symm (b.developed _ _).symm⟩

#print axioms at_corner
#print axioms at_end
end Drawing
end TriangleTree.SmallTest
