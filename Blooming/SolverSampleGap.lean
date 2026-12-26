import SolverSampleFits

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open SaddleMount
variable {r a t u : ℝ} {i j k : ℕ} {p q : Profile}

theorem tiny (s : Pair.Small r) : r^24 ≤ 1/1000000 := by
  have a := s.drop 24 0
  rw [pow_zero] at a
  linarith only [a]

theorem center_gap (a : j < k) : 1 ≤ center k - center j := by
  have b : (j : ℝ)+1 ≤ (k : ℝ) := by exact_mod_cast a
  unfold center
  linarith only [b]

theorem width (s : Pair.Small r) (f : Fits p) (j : ℕ) :
    r^24/16 ≤ longitudinal r j p.high - longitudinal r j p.low := by
  have b := mul_le_mul_of_nonneg_left f.wide (pow_nonneg s.pos.le 24)
  unfold longitudinal
  linarith only [b]

theorem separate (s : Pair.Small r) (a : j < k) (ht : |t| ≤ 5) (hu : |u| ≤ 5) :
    (center k - center j)/2 ≤ longitudinal r k u - longitudinal r j t := by
  have g := mul_le_mul_of_nonneg_left
    (show -10 ≤ u-t by linarith only [abs_le.mp ht,abs_le.mp hu]) (pow_nonneg s.pos.le 24)
  unfold longitudinal
  linarith only [g,tiny s,center_gap a]

theorem spaced (s : Pair.Small r) (a : j < k) (f : Fits p) (g : Fits q)
    (b c : Bool) :
    1/2 ≤ longitudinal r k (atEnd q c) - longitudinal r j (atEnd p b) := by
  linarith only [center_gap a,separate s a (f.endpoint b) (g.endpoint c)]

theorem distance {d : Side} {x y : V} {m : ℝ} (h : 0 ≤ m) (z : m ≤ d.Y y - d.Y x) :
    m^2 ≤ sq (SaddleKin.sub y x) := by
  have b := pow_le_pow_left₀ h z 2
  cases d <;> simp only [Side.Y,SaddleKin.sq,dot,SaddleKin.sub] at b ⊢ <;>
    linarith only [b,sq_nonneg (y.x-x.x),sq_nonneg (y.y-x.y),sq_nonneg (y.z-x.z)]

theorem sample_distance (d : Side) (s : Pair.Small r) (f : Fits p) :
    (r^24/16)^2 ≤ sq (SaddleKin.sub (point d r i j a p p.high)
      (point d r i j a p p.low)) := by
  apply distance (d:=d) (div_nonneg (pow_nonneg s.pos.le 24) (by norm_num))
  rw [along,along]
  exact width s f j

#print axioms spaced
#print axioms sample_distance

end TriangleTree.FanSample
