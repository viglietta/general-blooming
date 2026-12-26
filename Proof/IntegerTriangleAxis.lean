import IntegerTriangleRoot
import IntegerTrianglePair

noncomputable section
namespace TriangleTree.Book.Clear
open SaddleKin Attach Attach.Backbone

theorem rational_pitch {r : ℝ} {a b : V} (h : Backbone r a b)
    (a0 : ∃ q : ℚ, r = (q:ℝ)) :
    ∃ s c : ℚ, Real.sin (startAngle a b ((r^140/2)/span a b)) = (s:ℝ) ∧
      Real.cos (startAngle a b ((r^140/2)/span a b)) = (c:ℝ) ∧ s^2+c^2=1 := by
  obtain ⟨q,rfl⟩ := a0
  obtain ⟨u,v⟩ := rational_scale h
  refine ⟨_,_,u,v,?_⟩
  have z := Real.sin_sq_add_cos_sq
    (startAngle a b ((((q:ℝ)^140)/2)/span a b))
  rw [u,v] at z
  exact_mod_cast z
end TriangleTree.Book.Clear

namespace TriangleTree.Book.Jacket.Grid
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing Attach
set_option maxRecDepth 4096
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 512

theorem charted_rational {k : ℕ} (I : SingleCut.Instance k) :
    ∃ s c : ℚ, Real.sin (charted I).φ = (s:ℝ) ∧
      Real.cos (charted I).φ = (c:ℝ) ∧ s^2+c^2=1 :=
  Clear.rational_pitch (binding I (Crossing.Canonical.left I) (Crossing.Canonical.right I))
    (Crossing.Canonical.parameter_cast I)

#print axioms charted_rational
end TriangleTree.Book.Jacket.Grid

namespace SaddleMount.TrianglePair
open ExplicitNormal EffectivePlane

def start (z : ℚ) : V := (z,0,0)
def inPage (c s x y : ℚ) : V := (x,c*y,s*y)
def vertical (c s : ℚ) : V := (0,-s,c)

theorem hub_face {s c : ℚ} (e : s^2+c^2=1) (a b x y : ℚ) :
    Face (start a) (start b) (inPage c s x y) (vertical c s) := by
  have w : dot (vertical c s) (vertical c s) = 1 := by
    simp only [dot,vertical]
    nlinarith only [e]
  exact ⟨⟨w,by simp [start,dot,vertical]⟩,⟨w,by unfold start inPage vertical dot; ring⟩⟩

theorem hub_volume {s c a b x y u v : ℚ} (d : b ≠ a) (z : s ≠ 0) (w : y ≠ 0) (t : v ≠ 0) :
    vol (start b-start a) (inPage c s x y-start a) (inPage 1 0 u v-start a) ≠ 0 := by
  have e : vol (start b-start a) (inPage c s x y-start a) (inPage 1 0 u v-start a) =
      -((b-a)*s*y*v) := by
    simp [start,inPage,vol]
    ring
  rw [e]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr d) z) w) t)

theorem normalized_hubs {k : ℕ} (I : SingleCut.Instance k)
    (a b x y u v : ℚ) :
    ∃ s c : ℚ,
      Real.sin (TriangleTree.Book.Jacket.Grid.charted I).φ = (s:ℝ) ∧
      Real.cos (TriangleTree.Book.Jacket.Grid.charted I).φ = (c:ℝ) ∧
      Face (start a) (start b) (inPage c s x y) (vertical c s) ∧
      Face (start a) (start b) (inPage 1 0 u v) (vertical 1 0) := by
  obtain ⟨s,c,h,g,e⟩ := TriangleTree.Book.Jacket.Grid.charted_rational I
  exact ⟨s,c,h,g,hub_face e a b x y,hub_face (by norm_num) a b u v⟩

#print axioms normalized_hubs
#print axioms hub_volume
end SaddleMount.TrianglePair
