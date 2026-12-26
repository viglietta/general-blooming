import SurfaceFlag
import DiskBase

noncomputable section
namespace SurfaceExact
open scoped Classical

abbrev R3 := ℝ × ℝ × ℝ
def valid (p : R3) : Prop :=
  0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.1 + p.2.1 + p.2.2 = 1

variable {V E F X : Type} [TopologicalSpace X]

structure Chart (ends : E → Finset V) (sides : E → Finset F) (S : Set X) where
  point : Flag ends sides → R3 → X
  continuous : ∀ a, Continuous (point a)
  eq : ∀ a b u v, valid u → valid v →
    (point a u = point b v ↔ u = v ∧ (0 < u.1 → a.x = b.x) ∧
      (0 < u.2.1 → a.e = b.e) ∧ (0 < u.2.2 → a.f = b.f))
  cover : ∀ p, p ∈ S ↔ ∃ a u, valid u ∧ point a u = p

namespace Chart
variable {ends : E → Finset V} {sides : E → Finset F} {S : Set X}

def flip (p : R3) : R3 := (p.2.2,p.2.1,p.1)
theorem valid_flip {p : R3} (h : valid p) : valid (flip p) :=
  ⟨h.2.2.1,h.2.1,h.1,by dsimp [flip]; linarith [h.2.2.2]⟩

def swap (c : Chart ends sides S) : Chart sides ends S where
  point a u := c.point a.swap (flip u)
  continuous a := (c.continuous _).comp
    (continuous_snd.snd.prodMk (continuous_snd.fst.prodMk continuous_fst))
  eq a b u v hu hv := by
    rw [c.eq _ _ _ _ (valid_flip hu) (valid_flip hv)]
    have e : flip u = flip v ↔ u = v :=
      ⟨fun h => congrArg flip h,fun h => congrArg flip h⟩
    rw [e]
    simp only [Flag.swap,flip,and_assoc,and_comm,and_left_comm]
  cover p := by
    rw [c.cover]
    constructor
    · rintro ⟨a,u,h,rfl⟩
      exact ⟨a.swap,flip u,valid_flip h,rfl⟩
    · rintro ⟨a,u,h,rfl⟩
      exact ⟨a.swap,flip u,valid_flip h,rfl⟩

end Chart
end SurfaceExact
