import KinematicAssembly
import MountTurn

noncomputable section
namespace SaddleKin.Bridge

open SaddleMount

variable {ρ : ℝ} (I J : Band) (tested : Bool)

theorem scale (S : Pair.Small ρ) :
    Scale (1/ρ) (1/ρ^40) (1/ρ^3) (ρ^6) (ρ^10) (2*ρ^20) (ρ^24) := by
  have hρ := S.pos
  have h : 1000000 ≤ 1/ρ := by
    rw [le_div_iff₀ hρ]
    linarith [S.tiny]
  simpa only [one_div,inv_pow,inv_inv,div_eq_mul_inv,one_mul] using powers h

theorem slopes_ok (S : Pair.Small ρ) (d : Side) {k : ℕ} (hk : 1 ≤ k)
    (hkn : (k:ℝ) ≤ 1/ρ) :
    0 ≤ (d.mount (scale S)).A k ∧ (d.mount (scale S)).A k ≤ 2*ρ^39 := by
  have hρ := S.pos
  have ⟨a,b⟩ := slope_bound (scale S) (d.base_bound (scale S)) hk hkn
  have e := (intercept_bound (scale S) (show 1 ≤ (k:ℝ) by exact_mod_cast hk)
    hkn (d.base_bound (scale S))).2
  change (1/ρ^40) * (d.mount (scale S)).A k ≤ (d.mount (scale S)).I k at b
  change (d.mount (scale S)).I k ≤ 2*(k:ℝ) at e
  refine ⟨a,?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < 1/ρ^40 by positivity)
  rw [show (1/ρ^40)*(2*ρ^39) = 2*(1/ρ) by field_simp]
  linarith

def mountedPair (S : Pair.Small ρ) (k l : ℕ) : Pair :=
  Pair.mount ρ k l ((Side.left.mount (scale S)).A k)
    ((Side.right.mount (scale S)).A l) I J tested

theorem chart_eq (S : Pair.Small ρ) (x : ℝ) :
    chart (1/ρ^3) (ρ^24) x = ρ^27*x/2 := by
  have := S.pos
  unfold chart
  field_simp

theorem recenterL (S : Pair.Small ρ) {k : ℕ} (hk : 1 ≤ k) (hk' : (k:ℝ) ≤ 1/ρ)
    (l : ℕ) (s y z : ℝ) :
    let p := mountedPair I J tested S k l
    Side.left.rotate (scale S) k (chart (1/ρ^3) (ρ^24) s) ⟨p.x y z,y,z⟩ =
      p.leftTurn ρ ((Side.left.mount (scale S)).A k) s y z := by
  intro p
  let A := (Side.left.mount (scale S)).A k
  have h := (Side.left.plate (scale S) hk hk').dpos.ne'
  have hp : leftPlane k (2*ρ^20*k) (ρ^10) A ⟨p.x y z,y,z⟩ := rfl
  rw [chart_eq S]
  exact (left_turn h hp (1/ρ^3) (center (1/ρ) (1/ρ^40) k) (ρ^27*s/2)).trans
    (left_turn h hp (1/ρ^3) 0 (ρ^27*s/2)).symm

theorem recenterR (S : Pair.Small ρ) {l : ℕ} (hl : 1 ≤ l) (hl' : (l:ℝ) ≤ 1/ρ)
    (k : ℕ) (t u w : ℝ) :
    let p := mountedPair I J tested S k l
    Side.right.rotate (scale S) l (chart (1/ρ^3) (ρ^24) t) ⟨u,p.v u w,w⟩ =
      p.rightTurn ρ ((Side.right.mount (scale S)).A l) t u w := by
  intro p
  let A := (Side.right.mount (scale S)).A l
  have h := (Side.right.plate (scale S) hl hl').dpos.ne'
  have hp : rightPlane l (2*ρ^20*l) (ρ^10) A ⟨u,p.v u w,w⟩ := rfl
  rw [chart_eq S]
  exact (right_turn h hp (1/ρ^3) (center (1/ρ) (1/ρ^40) l) (ρ^27*t/2)).trans
    (right_turn h hp (1/ρ^3) 0 (ρ^27*t/2)).symm

theorem mounted_crossing (S : Pair.Small ρ) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    {s t imax jmax : ℝ} (hs : I.Contains s) (ht : J.Contains t)
    (hs' : |s| ≤ 5) (ht' : |t| ≤ 5) (il : (k:ℝ) ≤ imax) (jl : (l:ℝ) ≤ jmax)
    (im : imax ≤ 1/ρ) (jm : jmax ≤ 1/ρ) :
    let p := mountedPair I J true S k l
    ∃ y z u w,
      p.InsideLeft ρ jmax y z (Pair.row ρ k l ((Side.left.mount (scale S)).A k)) ∧
      p.InsideRight ρ imax u w (Pair.col ρ k l ((Side.right.mount (scale S)).A l)) ∧
      Side.left.rotate (scale S) k (chart (1/ρ^3) (ρ^24) s) ⟨p.x y z,y,z⟩ =
        Side.right.rotate (scale S) l (chart (1/ρ^3) (ρ^24) t) ⟨u,p.v u w,w⟩ := by
  have ⟨a,b⟩ := slopes_ok S Side.left hk (il.trans im)
  have ⟨c,d⟩ := slopes_ok S Side.right hl (jl.trans jm)
  obtain ⟨y,z,u,w,hx,hv,e,_⟩ := Pair.mounted_crossing S (by exact_mod_cast hk) il im
    (by exact_mod_cast hl) jl jm a b c d hs ht hs' ht'
  refine ⟨y,z,u,w,hx,hv,?_⟩
  rw [recenterL I J true S hk (il.trans im) l,recenterR I J true S hl (jl.trans jm) k]
  exact e

theorem mounted_clear (S : Pair.Small ρ) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hk' : (k:ℝ) ≤ 1/ρ) (hl' : (l:ℝ) ≤ 1/ρ)
    {s t : ℝ} (hs : |s| ≤ 5) (ht : |t| ≤ 5)
    (safe : tested = true → 1/2 ≤ max (I.dist 1 s) (J.dist 1 t)) (y z u w : ℝ) :
    let p := mountedPair I J tested S k l
    p.Extents ρ y z u w → 0 ≤ p.depthL ρ y z → p.depthL ρ y z ≤ 2/ρ^3 →
    0 ≤ p.depthR ρ u w → p.depthR ρ u w ≤ 2/ρ^3 →
    let a := Side.left.rotate (scale S) k (chart (1/ρ^3) (ρ^24) s) ⟨p.x y z,y,z⟩
    let b := Side.right.rotate (scale S) l (chart (1/ρ^3) (ρ^24) t) ⟨u,p.v u w,w⟩
    ¬ (|a.x-b.x| ≤ ρ^47 ∧ |a.y-b.y| ≤ ρ^47 ∧ |a.z-b.z| ≤ ρ^47) := by
  intro p E q1 q2 q3 q4
  have ⟨a,b⟩ := slopes_ok S Side.left hk hk'
  have ⟨c,d⟩ := slopes_ok S Side.right hl hl'
  dsimp only
  rw [recenterL I J tested S hk hk' l,recenterR I J tested S hl hl' k]
  exact Pair.mounted_clear S ((abs_of_nonneg (Nat.cast_nonneg k)).le.trans hk')
    ((abs_of_nonneg (Nat.cast_nonneg l)).le.trans hl') a b c d I J tested hs ht safe y z u w
    E q1 q2 q3 q4

end SaddleKin.Bridge

#print axioms SaddleKin.isometry
#print axioms SaddleKin.continuous_turn
#print axioms SaddleKin.Side.mounting
#print axioms SaddleKin.Side.root_clear
#print axioms SaddleKin.Side.separated
#print axioms SaddleKin.Side.flat_location
#print axioms SaddleKin.Bridge.mounted_crossing
#print axioms SaddleKin.Bridge.mounted_clear
