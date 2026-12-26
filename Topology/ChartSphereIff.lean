import ChartOpen
import SphereLift
import SurfaceReverseEuler
import VertexCellRound

noncomputable section
namespace SurfaceExact.Chart
open Set
open scoped Classical
set_option maxHeartbeats 750000

variable {V E F X : Type} {ends : E → Finset V} {sides : E → Finset F}
variable [TopologicalSpace X] {W : Set X}

variable [Fintype V] [Fintype E] [Fintype F] [T2Space X]
variable (c : Chart ends sides W)
include c

theorem exact_of_sphere (sph : UnitSphere ≃ₜ W) : AllExact ends sides := by
  intro b hb
  have h₃ (i j k : Node V E F) (p : W) (hi : p ∈ c.openStar i)
      (hj : p ∈ c.openStar j) (hk : p ∈ c.openStar k) : (b i j ^^ b j k) = b i k := by
    obtain ⟨a,u,hu,he⟩ := (c.cover _).mp p.property
    have m (n : Node V E F) (hn : p ∈ c.openStar n) : a.has n :=
      ((c.star_iff a hu n).mp (he.symm ▸ (show p.val ∈ c.star n from hn))).1
    exact hb a i j k (m _ hi) (m _ hj) (m _ hk)
  obtain ⟨f,hf⟩ := sphere_colors (Round.homeomorphism.trans sph) c.openStar b
    c.star_open c.star_cover h₃ c.star_connected
  refine ⟨f,?_⟩
  intro a i j hi hj
  let u : R3 := (1/3,1/3,1/3)
  have hu : valid u := by norm_num [valid,u]
  let p : W := ⟨c.point a u,(c.cover _).mpr ⟨a,u,hu,rfl⟩⟩
  exact (hf i j p ⟨a,hi,u,hu,center_positive i,rfl⟩
    ⟨a,hj,u,hu,center_positive j,rfl⟩).symm

theorem sphere_iff [Nonempty F] (h : AtlasCore ends sides) :
    Nonempty ({p : R3 | p.1^2 + p.2.1^2 + p.2.2^2 = 1} ≃ₜ W) ↔
    Fintype.card V + Fintype.card F = Fintype.card E + 2 := by
  constructor
  · rintro ⟨sph⟩
    exact h.euler (c.exact_of_sphere sph)
  intro e
  exact roundSphere (c.sphere ⟨⟨h.ends2,h.sides2,h.around,h.connected,e⟩,
    h.dual,h.links,h.rims,h.everyV,h.everyF⟩)

end SurfaceExact.Chart
