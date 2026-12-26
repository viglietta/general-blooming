import SolverSampleStrip

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open SaddleMount
open Book.Attach (tangent)
variable {r a t u : ℝ} {i j k : ℕ} {p q : Profile}

structure Inside (d : Side) (r : ℝ) (x : V) : Prop where
  ahead : 0 < d.Y x
  near : d.Y x ≤ 2/r
  level : |d.base x.z| ≤ 1/4

theorem level_bound (s : Pair.Small r) (u : |center i| ≤ 1/r) (w : |center j| ≤ 1/r)
    (f : Fits p) (b : Bool) :
    |height r i j p (atEnd p b)| ≤ 3*r^18 := by
  have z := GuardChord.saddle_bound s u w
  have c : |tangent r j| ≤ 2*r^19 := GuardChord.tangent_bound s w
  have h := f.endpoint b
  have g := Pair.abs_prod (abs_of_pos (pow_pos s.pos 44)).le (f.value h)
  have e := Pair.abs_prod c (Pair.abs_prod (abs_of_pos (pow_pos s.pos 24)).le h)
  rw [height,support,longitudinal,add_sub_cancel_left]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add z e)) g).trans ?_)
  linarith only [s.drop 43 18,s.drop 44 18,pow_pos s.pos 43,pow_pos s.pos 44]

theorem sample_inside (d : Side) (s : Pair.Small r) (u : |center i| ≤ 1/r) (w : |center j| ≤ 1/r)
    (f : Fits p) (b : Bool) :
    Inside d r (point d r i j a p (atEnd p b)) := by
  have lo : 1 ≤ center j := by unfold center; linarith only [Nat.cast_nonneg (α:=ℝ) j]
  have hi := (abs_le.mp w).2
  have e := abs_le.mp (Pair.abs_prod (abs_of_pos (pow_pos s.pos 24)).le (f.endpoint b))
  constructor
  · rw [along,longitudinal]
    linarith only [lo,e,s.drop 24 0]
  · rw [along,longitudinal]
    linarith only [lo,hi,e,s.drop 24 0,show 2/r = 1/r + 1/r by ring]
  · have c : |height r i j p (atEnd p b)| ≤ 1/4 := by
      linarith only [level_bound s u w f b,s.drop 18 0,pow_pos s.pos 18]
    cases d
    · exact c
    · simpa only [Side.base,point,expose,signed,neg_neg] using c

theorem Strip.inside {m : ℕ} (L : Strip m) (d : Side) (s : Pair.Small r)
    (u : |center i| ≤ 1/r) (w : ∀ j, |center (L.station j)| ≤ 1/r)
    (ok : ∀ j, Fits (L.profile j)) (x : Index m) :
    Inside d r (L.node d r i a x) :=
  sample_inside d s u (w (cell x)) (ok (cell x)) (upper x)

#print axioms Strip.inside

end TriangleTree.FanSample
