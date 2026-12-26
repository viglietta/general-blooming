import SurfaceJoin
import SurfaceGlue
import DiskVertex

noncomputable section
namespace SurfaceExact
open Set
open scoped Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 5500

variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F]
variable {ends : E → Finset V} {sides : E → Finset F}

namespace Chart

theorem sphere [Nonempty F] {X : Type} [TopologicalSpace X] [T2Space X] {W : Set X}
    (c : Chart ends sides W) (H : Atlas ends sides) :
    Nonempty (Metric.sphere (0 : R3) 1 ≃ₜ W) := by
  obtain ⟨Q,primal,dual⟩ := H.toMesh.partition H.dual
  let P := Finset.univ \ Q
  have t (e : E) : e ∈ P ↔ e ∉ Q := by simp [P]
  apply c.paired H primal t
  · exact c.grown_cone H (fun v => c.vertexCone P v H) primal ⟨fun _ h => h,fun _ h _ => h⟩
  exact c.swap.grown_cone H.flip (fun v => c.swap.vertexCone Q v H.flip) dual
    ⟨fun _ h => h,fun _ h _ => h⟩

end Chart
end SurfaceExact
