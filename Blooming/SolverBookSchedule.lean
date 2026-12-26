import SolverBookCrossing

noncomputable section
namespace TriangleTree.Book.Clear
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin (V Side coords)
open SaddleMount
open Crossing FanSample
open scoped Classical
set_option maxHeartbeats 165000
set_option synthInstance.maxSize 512

open Comparisons Comparisons.Wing
variable {n : ℕ} {I : SingleCut.Instance n} {r : ℝ}
    (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))

open Attach Deck

variable {δ : ℝ} {P Q X Y : V} {v : Blade I → ℝ} {f g : Face} {θ : ℝ}

open Real
open FreeNet.Distributed.Twelve.Front (dial)

variable (w : |δ| ≤ 3)

structure Schedule (θ : ℝ) where
  dialAt : ℝ → Blade I → ℝ
  aperture : ℝ → ℝ
  cont : Continuous dialAt
  swing : Continuous aperture
  start : dialAt 0 = dial r (home I)
  stop : dialAt 1 = finish S T
  first : aperture 0 = θ
  last : aperture 1 = π
  order : ∀ t, aperture t = θ ∨ dialAt t = finish S T
  safe : ∀ t, Passage S T w (dialAt t) (aperture t)

structure Ready (η : ℝ) : Prop where
  pos : 0 < η
  small : η ≤ π/4
  start : ∀ θ, 0 < θ → θ ≤ η → Passage S T w (dial r (home I)) θ
  stop : Passage S T w (finish S T) π
  path : ∀ θ, 0 < θ → θ ≤ η → I.canReverse → Nonempty (Schedule S T w θ)

theorem final_turn (s : Stage S T (finish S T)) (lo : 0 < θ) (hi : θ ≤ π) :
    Passage S T w (finish S T) θ := by
  refine ⟨s,lo,hi,.inr rfl,?_⟩
  intro i j P Q p q
  have h := hinge_line S T
  exact cone_apart h.toBackbone h.start h.stop (row_plane S T w i p) (col_plane S T w j q)
    (row_cone S T w i p _) (col_cone S T w j q _) lo hi

theorem scheduled (lo : r^2 ≤ δ) : ∃ η : ℝ, Ready S T w η := by
  obtain ⟨R⟩ := compact_route S T
  obtain ⟨a,g,e⟩ := allowance S T w lo R
  let η := min a (π/4)
  have b : η ≤ π/4 := min_le_right _ _
  have d : η ≤ π := by linarith only [b,pi_pos]
  have good {θ : ℝ} (u : 0 < θ) (x : θ ≤ η) {v : Blade I → ℝ} (t : v ∈ R.K) :
      Passage S T w v θ := by
    have c := e θ (by rw [abs_of_pos u]; exact x.trans (min_le_left _ _))
    exact ⟨R.stage v t,u,x.trans d,.inl c.narrow,fun i j => c.apart i j v t⟩
  refine ⟨η,lt_min g (by positivity),b,fun _ u x => good u x R.start,
    final_turn S T w (R.stage _ R.stop) pi_pos le_rfl,?_⟩
  intro θ u x yes
  obtain ⟨F⟩ := R.flight yes (x.trans d)
  refine ⟨⟨F.dialAt,F.aperture,F.cont,F.swing,F.start,F.stop,F.first,F.last,F.order,?_⟩⟩
  intro t
  rcases F.order t with o|o
  · rw [o]
    exact good u x (F.mem t)
  rw [o]
  exact final_turn S T w (R.stage _ R.stop) (u.trans_le (F.bound t).1) (F.bound t).2

#print axioms scheduled
end TriangleTree.Book.Clear
