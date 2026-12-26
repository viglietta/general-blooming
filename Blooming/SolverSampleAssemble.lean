import SolverSampleChain
import SolverSampleMount

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open FreeNet.Distributed.Twelve
open Book.Attach

variable {E : Type} [Fintype E] {r : ℝ} {n i m u : ℕ} (G : Incidence E n)
    (S : Space r n) (d : Side) (h : i < n)

include h
theorem track_rail :
    Rail r ((G.track S (sign d)).line i) ((G.track S (sign d)).slope i / reach r) :=
  ⟨S.toSmall,small_line G S (sign d) h,small_rate G S (sign d) h⟩

theorem track_plane {j : ℕ} (b : j = i ∨ j = i+1) :
    let C := G.track S (sign d)
    d.plane (center i) (tangent r i) (r^10) (C.slope i/reach r) (vertex C d r j) := by
  rcases b with rfl|rfl
  · exact (ends_on_plane G S d h).1
  exact (ends_on_plane G S d h).2

def assemble (L : Strip u) (ok : ∀ j, Fits (L.profile j))
    (w : ∀ j, |center (L.station j)| ≤ 1/r) (len : m+1 = 2*u) : Chart m :=
  let C := G.track S (sign d)
  let a := C.slope i / reach r
  { side := d
    station := center i
    tilt := tangent r i
    rise := r^10
    rate := a
    apex := vertex C d r (front d i)
    pivot := vertex C d r (back d i)
    sample := fun x => L.node d r i a (Fin.cast len x)
    apex_plane := track_plane G S d h (front_edge d i)
    pivot_plane := track_plane G S d h (back_edge d i)
    sample_plane := fun _ => on_plane d
    root := fun x => mounted_root C d S.toSmall h (track_rail G S d h)
      (L.inside d S.toSmall (bounds S h) w ok (Fin.cast len x))
    turn := fun x y l =>
      have t : Fin.cast len x < Fin.cast len y := l
      mounted_ray C d S.toSmall h (track_rail G S d h)
        (L.inside d S.toSmall (bounds S h) w ok (Fin.cast len x))
        (L.along_strict d i a S.toSmall ok t)
        (L.height_strict d i a S.toSmall ok t) }

#print axioms assemble

end TriangleTree.FanSample
