import DiskBase
import SurfaceMates

noncomputable section
namespace SurfaceExact

variable {V E F X : Type} [TopologicalSpace X]
  {ends : E → Finset V} {sides : E → Finset F}

def DiskArc (U : Set X) (x y : X) : Prop :=
  ∃ f : DiskI → X, Continuous f ∧ Function.Injective f ∧ f 0 = x ∧ f 1 = y ∧ Set.range f = U

def segmentSet (S : Finset V) (seg : Flag ends sides → DiskI → X) : Set X :=
  {x | ∃ p, p.x ∈ S ∧ x ∈ Set.range (seg p)}

structure Segments (S : Finset V) (I : Finset E) (seg : Flag ends sides → DiskI → X)
    (link : Flag ends sides → Prop) : Prop where
  cont : ∀ p, p.x ∈ S → Continuous (seg p)
  inj : ∀ p, p.x ∈ S → Function.Injective (seg p)
  eq : ∀ p q, p.x ∈ S → q.x ∈ S → p ≠ q → ∀ s t, seg p s = seg q t ↔
    (s = 0 ∧ t = 0 ∧ p.corner q) ∨ (s = 1 ∧ t = 1 ∧ Flag.across I p q ∧ link p)

end SurfaceExact
