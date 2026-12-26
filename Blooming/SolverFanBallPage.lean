import SolverFanBallRoot
import SolverFanBallIncline

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

structure Page (ι : Type) (n : ℕ) (μ : ℝ) where
  layout : Layout ι n
  root : Profile n μ
  count : ι → ℕ
  large : ∀ i, 2 ≤ count i
  tip : ∀ i, Profile (count i) μ
  reverse : Bool

namespace Page
variable {ι : Type} {n : ℕ} {μ : ℝ} (W : Page ι n μ)

def solid := Block.solid W.root ∪ ⋃ i, Block.solid (W.tip i)
def skin := Block.skin W.root W.layout.free ∪ ⋃ i, Block.skin (W.tip i) (fun j => j ≠ 0)
def base := W.layout.atSide none
def atEdge (i : ι) := W.layout.atSide (some i)
def rootMap := W.layout.root W.root
def tipMap (i : ι) := Tip.chart W.layout.H i (W.large i) W.reverse (W.tip i)
def chart : Option ι → Point → Point
  | none => W.rootMap.f
  | some i => (W.tipMap i).f

structure Fits : Prop where
  join : ∀ i u z, u ∈ UnitRange → z ∈ UnitRange →
    Block.mark W.root (W.atEdge i) u z = Block.mark (W.tip i) 0 (parameter W.reverse u) z
  meet : ∀ i, Block.solid W.root ∩ Block.solid (W.tip i) ⊆ Block.wall W.root (W.atEdge i)
  apart : ∀ i j, i ≠ j → Disjoint (Block.solid (W.tip i)) (Block.solid (W.tip j))

theorem root_attach (i : ι) {u z : ℝ} (h : u ∈ UnitRange) (k : z ∈ UnitRange) :
    W.chart none (W.layout.H.attach i u z) = Block.mark W.root (W.atEdge i) u z := by
  rw [← W.layout.port W.root]
  exact (W.rootMap.boundary _ _ _ h k).2

def star (a : W.Fits) : Star W.layout.H where
  f := W.chart
  cont := by
    rintro (_|i)
    · exact W.rootMap.cont
    exact (W.tipMap i).cont
  inj := by
    rintro (_|i)
    · exact W.rootMap.inj
    exact (W.tipMap i).inj
  matchAt i u z h k := (W.root_attach i h k).trans ((a.join i u z h k).trans
    (Tip.seam W.layout.H i (W.large i) W.reverse (W.tip i) h k).symm)
  only := by
    intro i p h
    have m : p ∈ Block.solid W.root ∩ Block.solid (W.tip i) :=
      ⟨W.rootMap.onto.subset h.1,(W.tipMap i).onto.subset h.2⟩
    obtain ⟨u,v,z,k,e⟩ := a.meet i m
    exact ⟨_,⟨u,v,z,k,rfl⟩,(W.root_attach i v k).trans e.symm⟩
  separate := by
    intro i j h
    exact (a.apart i j h).mono (W.tipMap i).onto.subset (W.tipMap j).onto.subset

#print axioms star
end Page
end TriangleTree.Book.Jacket
