import DividerUniform
import DividerSpineInvariantInput

noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleShell SaddleShell.DividerMotion SaddleShell.ActualFaces
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n}

open Real
namespace Scheme.Launch
variable {r D μ η δ : ℝ} {Z : Scheme I} {S : Scale I r D} (L : Z.Launch S)

theorem plain_shallow {σ u : ℝ} {q : Blade I → ℝ} (e : L.plain.At u σ q)
    (h : 0 ≤ σ) (g : σ ≤ L.σ) :
    ∀ i j, Z.link i j → Shallow (Z.list L.plain.get i) u := by
  apply Z.shallow_path L.plain.get L.small ⟨L.sz.le,L.smax⟩
  intro p
  rw [e _]
  change |π-σ-(π-L.σ)| ≤ L.σ
  rw [abs_le]
  constructor <;> linarith

theorem plain_start (h : L.σ ≤ π/3) : L.plain.build.Safe L.η 0 := by
  refine L.plain.safe L.initial_at L.inner ?_ (L.plain_shallow L.initial_at L.sz.le le_rfl)
  intro i
  rw [L.initial_at]
  exact Z.active_angle S ⟨L.sz,h⟩ ⟨L.sz.le,le_rfl⟩ (Front.start_stage Z S) i

theorem plain_finish (h : L.σ ≤ π/3) : L.plain.build.Safe L.η 1 := by
  refine L.plain.safe L.finish_at L.outer ?_ (L.plain_shallow L.finish_at le_rfl L.sz.le)
  intro i
  rw [L.finish_at]
  exact Z.active_angle S ⟨L.sz,h⟩ ⟨le_rfl,L.sz.le⟩ (Front.stop_stage Z S) i

def plain_model (h : L.σ ≤ π/3) (hs : Hinge.small r L.σ) (hD : RoomFor I D)
    (k : L.plain.build.Good μ L.η δ) : Model I :=
  ⟨Z,r,D,hD,S,L.σ,hs,L.plain,L.initial_at,μ,L.η,δ,k,L.plain_start h,L.plain_finish h,L.fixedEnd⟩

theorem thin {τ : ℝ} (hp : 0 < δ) (ht : 0 < τ) :
    ∃ μ, 0 < μ ∧ μ < τ ∧ L.plain.build.Good μ L.η δ := by
  obtain ⟨μ,k⟩ := L.plain.build.scale (lt_min L.pos ht) hp
  have a := k.small.1
  obtain ⟨b,c⟩ := lt_min_iff.mp k.far
  exact ⟨μ,a,by linarith only [a,c],⟨k.small,k.margin,b,k.free,k.thin⟩⟩

#print axioms plain_model
#print axioms thin
end Scheme.Launch
end FreeNet.Distributed.Twelve
