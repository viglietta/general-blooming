import SurfaceChart
import DiskSegments

noncomputable section
namespace SurfaceExact.Chart
open scoped Classical

variable {V E F X : Type} [TopologicalSpace X]
  {ends : E → Finset V} {sides : E → Finset F} {W : Set X}

def inside (P : Finset E) (a : Flag ends sides) (u : R3) : Prop :=
  if a.e ∈ P then u.2.2 ≤ 1/2 else 1/2 ≤ u.1

def rimAt (P I : Finset E) (a : Flag ends sides) (u : R3) : Prop :=
  if a.e ∈ P then u.2.2 = 1/2 ∨ (a.e ∉ I ∧ u.1 = 0 ∧ u.2.2 ≤ 1/2) else u.1 = 1/2

def zone (c : Chart ends sides W) (P : Finset E) (S : Finset V) : Set X :=
  {z | ∃ a : Flag ends sides, a.x ∈ S ∧ ∃ u, valid u ∧ inside P a u ∧ c.point a u = z}

def rim (c : Chart ends sides W) (P : Finset E) (S : Finset V) (I : Finset E) : Set X :=
  {z | ∃ a : Flag ends sides, a.x ∈ S ∧ ∃ u, valid u ∧ rimAt P I a u ∧ c.point a u = z}

structure Saturated (ends : E → Finset V) (P : Finset E) (S : Finset V) (I : Finset E) : Prop where
  sub : I ⊆ P
  full : ∀ e ∈ P, ends e ⊆ S → e ∈ I

def along (P I : Finset E) (a : Flag ends sides) (t : DiskI) : R3 :=
  if a.e ∈ P then
    if a.e ∈ I then ((1-t.val)/2,t.val/2,1/2)
    else (max (1/2-t.val) 0, t.val, min (1/2) (1-t.val))
  else (1/2,t.val/2,(1-t.val)/2)

def seg (c : Chart ends sides W) (P I : Finset E) (a : Flag ends sides) (t : DiskI) :=
  c.point a (along P I a t)

end SurfaceExact.Chart
end
