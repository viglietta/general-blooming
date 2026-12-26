import StripInterior
import DividerMotionOffset

namespace SaddleMount.Strip
open ExplicitNormal EffectivePlane
open SaddleShell (tilt inset)
open SaddleShell.DividerMotion (width depth)

def parameter (k : ℕ) : ℚ := 2^(10*k+3)

theorem parameter_large (k : ℕ) : 8 ≤ parameter k := by
  change 8 ≤ (2:ℚ)^(10*k+3)
  rw [show (8:ℚ) = 2^3 by norm_num]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

def edgeRay (z : V) : V := free (z.1,z.2.1,0)

def edge (a : Plane) (z : V) : Plane := (chart a (edgeRay z),z.2.2)

theorem edge_horiz (z : V) : dot (edgeRay z) vertical = 0 := by
  rw [dot_comm]
  apply snap_incident <;> norm_num [vertical,dot]

theorem edge_unit (a : Plane) (z : V) : dot (edge a z).1 (edge a z).1 = 1 := by
  rw [edge,chart_inner]
  exact free_unit _

theorem edge_perp {a : Plane} (ha : dot a.1 a.1 = 1) (z : V) : dot (edge a z).1 a.1 = 0 :=
  ((congrArg (dot (chart a (edgeRay z))) (chart_vertical ha).symm).trans
    (chart_inner a _ _)).trans (edge_horiz z)

noncomputable section

theorem edge_readout {a : Plane} {r : ℚ} (hr : 2 ≤ r) (ha : dot a.1 a.1 = 1) (z : V) :
    let L := firstSide hr ha (edge_unit a z) (edge_perp ha z)
    L.a = (edgeRay z).1 ∧ L.b = (edgeRay z).2.1 ∧ L.h = z.2.2 ∧ L.shift = span r := by
  obtain ⟨x,y,h,s⟩ := firstSide_data hr ha (edge_unit a z) (edge_perp ha z)
  refine ⟨x.trans ?_,y.trans ?_,h,s⟩ <;>
    simp only [edge,U,W,chart_inner] <;> simp [dot]

theorem edge_estimate {n : R} (z : V) (unit : len n = 1)
    (h : err (lift (z.1,z.2.1,0)) n ≤ 1) :
    err (lift (edgeRay z)) n ≤ 22 * err (lift (z.1,z.2.1,0)) n :=
  (free_error unit le_rfl h).2

theorem scale (k : ℕ) :
    ∃ μ : ℝ, 0 < μ ∧ μ < (1/2:ℝ)^k ∧
      width μ = span (parameter k) ∧ depth μ = ((span (parameter k))^2:ℚ) := by
  have u : 2 ≤ parameter k := by linarith [parameter_large k]
  have lo : (0:ℝ) < span (parameter k) := by exact_mod_cast span_pos u
  have hi : (span (parameter k):ℝ) < ((1/2:ℝ)^k)^10 := by
    have h := Rat.cast_le (K:=ℝ) |>.mpr (span_bounds u).2
    apply h.trans_lt
    unfold parameter
    push_cast
    rw [← pow_mul,mul_comm k,one_div,inv_pow,pow_add,div_eq_mul_inv,mul_inv]
    have p : 0 < ((2:ℝ)^(10*k))⁻¹ := by positivity
    linarith only [p]
  have ct : Continuous (fun x : ℝ => x^10) := by fun_prop
  obtain ⟨μ,hμ,e⟩ := intermediate_value_Icc (show (0:ℝ) ≤ (1/2:ℝ)^k by positivity)
    ct.continuousOn (show (span (parameter k):ℝ) ∈ Set.Icc ((0:ℝ)^10) (((1/2:ℝ)^k)^10)
      from ⟨by simpa using lo.le,hi.le⟩)
  change μ^10 = _ at e
  refine ⟨μ,lt_of_le_of_ne hμ.1 ?_,lt_of_le_of_ne hμ.2 ?_,e,?_⟩
  · intro z
    rw [←z] at e
    exact lo.ne (by simpa using e)
  · intro z
    rw [z] at e
    exact hi.ne e.symm
  · rw [depth,width,e,Rat.cast_pow]

variable {a n : Plane} {r : ℚ}

theorem last_unit (bs : List Plane) {ε : ℚ} (ha : dot a.1 a.1 = 1) (h : bends ε bs a) :
    dot (last bs a).1 (last bs a).1 = 1 := by
  induction bs generalizing a with
  | nil => exact ha
  | cons b bs ih => exact ih h.1 h.2.2.2

theorem path_side (bs : List Plane) (ha : dot a.1 a.1 = 1)
    (hn : dot n.1 n.1 = 1) (hp : dot n.1 a.1 = 0)
    (h : bends 4 bs a) (hr : 8*(2*bs.length+1:ℚ) ≤ r) :
    let w := last bs a
    let c := path bs a (fresh r a n)
    let S := (span r:ℝ)
    ∃ L : SaddleShell.Side, S/2 < L.shift ∧ L.shift < 3*S/2 ∧
      (∀ P : R, 0 ≤ L.slack P.1 P.2.1 P.2.2 ↔
        EffectivePlane.residual c (world w (SaddleShell.placed (S^2) P)) ≤ 0) ∧
      (∀ P : R, L.slack P.1 P.2.1 P.2.2 = 0 ↔
        EffectivePlane.residual c (world w (SaddleShell.placed (S^2) P)) = 0) := by
  intro w c S
  have ht : 2 ≤ r := by linarith [(Nat.cast_nonneg (α:=ℚ) bs.length)]
  have m : (bs.length:ℚ)^2 * 4 ≤ (2*bs.length:ℚ)^2 := le_of_eq (by ring)
  have r' : 8*(2*(bs.length:ℝ)+1) ≤ r := by exact_mod_cast hr
  have pr : 0 < radius w c := by
    have z := (abs_le.mp (path_radius bs ht ha hn hp h (by positivity) m)).1
    push_cast at z
    change 0 < radius (last bs a) (path bs a (fresh r a n))
    linarith only [r',z,Nat.cast_nonneg (α:=ℝ) bs.length]
  obtain ⟨j,k,_⟩ := path_error bs ha (fresh_unit r ha hn hp) (fresh_ne r ha hn hp) h
  have d := path_small bs ha hn hp h (by positivity) m hr
  exact ⟨side (S^2) (last_unit bs ha h) j k pr,d.1,d.2,
    fun P => side_inside _ P _ _ _ _,fun P => side_boundary _ P _ _ _ _⟩

theorem controls {μ z ψ δ : ℝ} (h : μ ∈ Set.Ioo (0:ℝ) (1/100))
    (lo : width μ / 2 < z) (hi : z < 3*width μ / 2)
    (turn : Real.arctan (2*width μ) ≤ δ) (bend : 4*width μ < inset ψ 1 1) :
    width μ * μ / 3 < z ∧ |z| ≤ 3*μ^10/μ ∧ tilt z (depth μ) < δ ∧
      2*depth μ^2 < z * inset ψ (depth μ) (depth μ) := by
  have u : 0 < width μ := pow_pos h.1 _
  have v : 0 < z := by linarith
  have s := mul_lt_mul_of_pos_left h.2 u
  refine ⟨by linarith,?_,?_,?_⟩
  · rw [abs_of_pos v,le_div_iff₀ h.1]
    change z*μ ≤ 3 * width μ
    linarith only [s,u,mul_lt_mul_of_pos_right hi h.1]
  · refine lt_of_lt_of_le (Real.arctan_strictMono ?_) turn
    rw [depth,div_lt_iff₀ v]
    linarith only [mul_lt_mul_of_pos_right lo u]
  · rw [SaddleShell.DividerMotion.inset_scaling,depth]
    have t := mul_lt_mul_of_pos_right lo (show 0 < 4*width μ by positivity)
    have w : 2*width μ^2 < z*inset ψ 1 1 := by
      linarith only [t,mul_lt_mul_of_pos_left bend v]
    linarith only [mul_lt_mul_of_pos_right w (sq_pos_of_pos u)]

#print axioms edge_readout
#print axioms edge_estimate
#print axioms scale
#print axioms path_side
#print axioms controls

end
end SaddleMount.Strip
