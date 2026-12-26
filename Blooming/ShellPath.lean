import ShellTree

namespace SaddleShell
noncomputable section
open Real

variable {S t u p d x : ℝ}

def β (S t u : ℝ) := u*(π-tilt S t)
def γ (S t u : ℝ) := (2-u)*tilt S t

def rearPath (S t d u : ℝ) : ℝ × ℝ :=
  if u ≤ 1 then release S t (β S t u) d else land S t (γ S t u) d

def bridgePath (S t p u : ℝ) : ℝ × ℝ :=
  if u ≤ 1 then (p*S,p*t) else ray 0 0 (γ S t u) (p*spanLen S t)

theorem bridge_initial (hs : 0 < S) (t p : ℝ) :
    (p*S,p*t) = ray 0 0 (tilt S t) (p*spanLen S t) := by
  obtain ⟨hx,hy⟩ := tilt_components hs t
  simp [ray,mul_assoc,hx,hy]

theorem continuous_bridge (hs : 0 < S) (t p d : ℝ) :
    Continuous (rearPath S t d) ∧ Continuous (bridgePath S t p) := by
  constructor
  · unfold rearPath
    apply Continuous.if_le
    · exact (bridge_path S t d).1.comp (show Continuous (β S t) by unfold β; fun_prop)
    · exact (bridge_path S t d).2.comp (show Continuous (γ S t) by unfold γ; fun_prop)
    · exact continuous_id
    · exact continuous_const
    · intro v hv
      change v = 1 at hv
      subst v
      rw [β,γ,one_mul,show (2:ℝ)-1=1 by norm_num,one_mul]
      exact (bridge_endpoints hs t d).2.1
  · unfold bridgePath
    apply Continuous.if_le
    · exact continuous_const
    · exact (ray_continuous 0 0 _).comp (show Continuous (γ S t) by unfold γ; fun_prop)
    · exact continuous_id
    · exact continuous_const
    · intro v hv
      change v = 1 at hv
      subst v
      rw [γ,show (2:ℝ)-1=1 by norm_num,one_mul]
      exact bridge_initial hs t p

theorem bridge_ends (S t p d : ℝ) :
    rearPath S t d 0 = (S-d,t) ∧ rearPath S t d 2 = (spanLen S t+d,0) ∧
    bridgePath S t p 0 = (p*S,p*t) ∧ bridgePath S t p 2 = (p*spanLen S t,0) := by
  simp [rearPath,bridgePath,β,γ,release,land,ray,sub_eq_add_neg]

theorem attachments (S t u : ℝ) :
    bridgePath S t 0 u = (0,0) ∧ bridgePath S t 1 u = rearPath S t 0 u := by
  unfold bridgePath rearPath
  split <;> simp [release,land,ray]

def dist2 (A B : ℝ × ℝ) : ℝ := (A.1-B.1)^2+(A.2-B.2)^2

theorem ray_dist (D t φ r s : ℝ) :
    dist2 (ray D t φ r) (ray D t φ s) = (r-s)^2 := by
  simpa [dist2] using ray_isometry D t φ r s 0 0

theorem rigid_bridge (hs : 0 < S) (t p q d e u : ℝ) :
    dist2 (rearPath S t d u) (rearPath S t e u) = (d-e)^2 ∧
    dist2 (bridgePath S t p u) (bridgePath S t q u) =
      ((p-q)*spanLen S t)^2 := by
  unfold rearPath bridgePath
  split
  · rw [release,release,ray_dist,bridge_initial hs t p,bridge_initial hs t q,ray_dist]
    exact ⟨rfl,by ring⟩
  · rw [land,land,ray_dist,ray_dist]
    exact ⟨by ring,by ring⟩

theorem first_range (hs : 0 < S) (ht : 0 < t)
    (hu : u ∈ Set.Icc (0:ℝ) 1) : β S t u ∈ Set.Icc 0 (π-tilt S t) := by
  have hp : 0 ≤ π-tilt S t := by linarith [pi_pos,(tilt_bounds hs ht).2]
  exact ⟨mul_nonneg hu.1 hp,mul_le_of_le_one_left hp hu.2⟩

theorem second_range (hs : 0 < S) (ht : 0 < t)
    (hu : u ∈ Set.Icc (1:ℝ) 2) : γ S t u ∈ Set.Icc 0 (tilt S t) := by
  have hp := (tilt_bounds hs ht).1.le
  exact ⟨mul_nonneg (sub_nonneg.mpr hu.2) hp,
    mul_le_of_le_one_left hp (by linarith [hu.1])⟩

theorem rear_clear (hs : 0 < S) (ht : 0 < t)
    (hu : u ∈ Set.Icc (0:ℝ) 2) (hd : 0 ≤ d) (hx : x < spanLen S t) :
    rearPath S t d u ≠ (x,0) := by
  unfold rearPath
  split
  · rename_i h
    intro he
    have hh := (release_height hs ht hd (first_range hs ht ⟨hu.1,h⟩)).1
    rw [he] at hh
    exact ht.not_ge hh
  · rename_i h
    exact landing_disjoint hs ht hd (second_range hs ht ⟨le_of_not_ge h,hu.2⟩) hx

theorem bridge_clear (hs : 0 < S) (ht : 0 < t)
    (hu : u ∈ Set.Ico (0:ℝ) 2) (hp : 0 < p) : 0 < (bridgePath S t p u).2 := by
  unfold bridgePath
  split
  · exact mul_pos hp ht
  · rename_i h
    have hg := second_range hs ht (show u ∈ Set.Icc (1:ℝ) 2 from ⟨le_of_not_ge h,hu.2.le⟩)
    exact landing_height hs ht (show 0 < p*spanLen S t by unfold spanLen; positivity)
      ⟨mul_pos (sub_pos.mpr hu.2) (tilt_bounds hs ht).1,hg.2⟩

theorem bridge_rear_contact (hs : 0 < S) (ht : 0 < t)
    (hu : u ∈ Set.Icc (0:ℝ) 2) (hp : p ≤ 1) (hd : 0 ≤ d) :
    bridgePath S t p u = rearPath S t d u ↔ p = 1 ∧ d = 0 := by
  refine ⟨fun he => ?_,?_⟩
  · unfold bridgePath rearPath at he
    split at he
    · rename_i h
      exact release_contact hs ht hd (first_range hs ht ⟨hu.1,h⟩) hp he.symm
    · have hl : 0 < spanLen S t := by unfold spanLen; positivity
      obtain ⟨hp',hd'⟩ := landing_contact he (mul_le_of_le_one_left hl.le hp) hd
      exact ⟨mul_right_cancel₀ hl.ne' (hp'.trans (one_mul _).symm),hd'⟩
  · rintro ⟨rfl,rfl⟩
    exact (attachments S t u).2

end
end SaddleShell
