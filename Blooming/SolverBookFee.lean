import SolverSampleWall
import SolverSampleSurplus
import MountHull

noncomputable section
namespace TriangleTree.Book.Clear
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin (V Side coords)
open SaddleMount
open Crossing FanSample
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

variable {r a t u y z : ℝ} {i j k : ℕ} {p : Profile} {b e : Band} {d : Side}

def fee (r : ℝ) (b : Band) (y : ℝ) := r^20/4 * b.dist (r^24) y - r^44/32
def Charge (r : ℝ) (b : Band) (g : Prop) (y z : ℝ) :=
  fee r b y ≤ z ∧ (g → r^46 ≤ z)

theorem uniform (s : Pair.Small r) (b : Band) (lo : -(3/128) ≤ z) (v : Bool) :
    let P := Profile.uniform b z
    fee r b (r^24 * atEnd P v) ≤ r^44 * P.height (atEnd P v) := by
  intro P
  have pr := s.pos
  have h : b.lo-1/32 ≤ atEnd P v ∧ atEnd P v ≤ b.hi+1/32 := by
    cases v <;> simp only [atEnd,P,Profile.uniform,ite_true,ite_false,Bool.false_eq_true] <;>
      constructor <;> linarith only [b.ordered]
  have f : b.dist (r^24) (r^24*atEnd P v) ≤ r^24/32 := by
    have l := mul_le_mul_of_nonneg_left h.1 (pow_pos pr 24).le
    have u := mul_le_mul_of_nonneg_left h.2 (pow_pos pr 24).le
    exact max_le (by positivity) (max_le (by linarith only [l]) (by linarith only [u]))
  have g : P.height (atEnd P v) = z := by simp [P,Profile.uniform,Profile.height]
  rw [fee,g]
  linarith only [mul_le_mul_of_nonneg_left f (pow_pos pr 20).le,
    mul_le_mul_of_nonneg_left lo (pow_pos pr 44).le]

theorem tilted (s : Pair.Small r) (w v : Bool) :
    let P := Profile.tilt w
    fee r (Distributed.wall w) (r^24*atEnd P v) ≤ r^44 * P.height (atEnd P v) := by
  intro P
  have q : (Distributed.wall w).Contains (FanSample.wall w) := by
    cases w <;> norm_num [Distributed.wall,FanSample.wall,Band.Contains,top,bot]
  have h := Band.dist_le (pow_pos s.pos 24) (x:=r^24*atEnd P v) q
  rw [← mul_sub,abs_mul,abs_of_pos (pow_pos s.pos 24)] at h
  have l : |atEnd P v| ≤ 4+1/32 := by
    cases v <;> norm_num [atEnd,P,Profile.tilt]
  have e : |atEnd P v-FanSample.wall w|/4-1/32 ≤ P.height (atEnd P v) := wall_bound w l
  rw [fee]
  linarith only [mul_le_mul_of_nonneg_left h (pow_pos s.pos 20).le,
    mul_le_mul_of_nonneg_left e (pow_pos s.pos 44).le]

theorem local_fee (s : Pair.Small r) (b e : Band) (v : Bool) :
    let P := Profile.band b e
    fee r b (r^24*atEnd P v) ≤ r^44 * P.height (atEnd P v) := by
  unfold Profile.band
  split
  · rename_i h
    rw [h.2]
    exact tilted s false v
  split
  · rename_i h
    rw [h.2]
    exact tilted s true v
  exact uniform s b le_rfl v

theorem profile_fee (s : Pair.Small r) (v : Bool) (g : Prop)
    (w : if g then p = Profile.wide z ∧ b = full else p = Profile.band b e)
    (lo : r^2 ≤ z) :
    Charge r b g (r^24*atEnd p v) (r^44*p.height (atEnd p v)) := by
  split at w
  · obtain ⟨rfl,rfl⟩ := w
    refine ⟨uniform s full (by linarith only [lo,sq_nonneg r]) v,fun _ => ?_⟩
    simp only [Profile.wide,Profile.uniform,Profile.height,zero_mul,add_zero]
    exact le_trans (le_of_eq (show r^46 = r^44*r^2 by ring))
      (mul_le_mul_of_nonneg_left lo (pow_pos s.pos 44).le)
  rename_i h
  subst p
  exact ⟨local_fee s b e v,fun a => (h a).elim⟩

theorem distant (s : Pair.Small r) (f : Fits p) (v : Bool) (ne : j ≠ k)
    (w : bounded b) (g : Prop) :
    Charge r b g (longitudinal r j (atEnd p v)-center k)
      (r^20*((center j-center k)^2/2)) := by
  let x := center j-center k
  have pr := s.pos
  have gap : 1 ≤ |x| := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact (center_gap h).trans (by unfold x; rw [abs_sub_comm]; exact le_abs_self _)
    exact (center_gap h).trans (le_abs_self _)
  have sy : |x| ≤ x^2 := by rw [← sq_abs]; nlinarith only [gap]
  have u := Pair.abs_prod (abs_of_pos (pow_pos pr 24)).le w.1
  have a := Pair.abs_prod (abs_of_pos (pow_pos pr 24)).le (f.endpoint v)
  have d := Band.dist_le (I:=b) (x:=longitudinal r j (atEnd p v)-center k) (pow_pos pr 24)
    ⟨le_rfl,b.ordered⟩
  have h : b.dist (r^24) (longitudinal r j (atEnd p v)-center k) ≤ 2*x^2 := by
    apply d.trans
    rw [longitudinal,abs_le]
    constructor <;> linarith only [abs_le.mp u,abs_le.mp a,gap,sy,le_abs_self x,neg_le_abs x,
      show x = center j-center k from rfl,tiny s]
  change Charge r b g _ (r^20*(x^2/2))
  constructor
  · unfold fee
    linarith only [mul_le_mul_of_nonneg_left h (pow_pos pr 20).le,pow_pos pr 44]
  intro _
  linarith only [mul_le_mul_of_nonneg_left (gap.trans sy) (pow_pos pr 20).le,
    s.drop 46 20,pow_pos pr 46]

#print axioms profile_fee
#print axioms distant
end TriangleTree.Book.Clear
