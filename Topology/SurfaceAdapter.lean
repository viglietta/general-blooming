import SurfaceRealize

noncomputable section
namespace SurfaceExact.Realization
open Set
open scoped Classical
set_option maxHeartbeats 900000

variable {V E F : Type} {ends : E → Finset V} {sides : E → Finset F}
variable (G : Realization ends sides)

theorem positive_label {A : Type} (f : A → R3) {t : ℝ} {x y : A} (n : 0 ≤ t)
    (h : 0 < t → x = y) : t • f x = t • f y := by
  rcases eq_or_lt_of_le n with e|g
  · rw [← e,zero_smul,zero_smul]
  rw [h g]

def chart : Chart ends sides (⋃ f, G.face f) where
  point := G.atFlag
  continuous a := by unfold atFlag; fun_prop
  cover := G.onto
  eq a b u v hu hv := by
    constructor
    · intro h
      obtain ⟨r,hr,s,hs,rfl⟩ := coordinates hu
      obtain ⟨t,ht,j,hj,rfl⟩ := coordinates hv
      rw [rew,rew] at h
      obtain ⟨rfl,w,f⟩ := G.compare hr hs ht hj h
      rcases eq_or_lt_of_le hr.1 with e|k
      · subst r
        exact ⟨by simp [weights], by simp [weights], by simp [weights],fun _ => f zero_lt_one⟩
      obtain ⟨rfl,x,y⟩ := w k
      exact ⟨rfl,fun l => x (sub_pos.mp (pos_of_mul_pos_right l k.le)),
        fun l => y (pos_of_mul_pos_right l k.le),fun l => f (sub_pos.mp l)⟩
    · rintro ⟨rfl,x,y,z⟩
      unfold atFlag
      rw [positive_label G.vertex hu.1 x,positive_label G.middle hu.2.1 y,
        positive_label G.center hu.2.2.1 z]

end SurfaceExact.Realization
