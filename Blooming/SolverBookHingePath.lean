import SolverBookHingeBond
import SolverSampleShellShift
import SolverBookBridgeFinal

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample Layout Spread
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {k : ℕ} {I : SingleCut.Instance k} {μ : ℝ}
open HingeTurn

open Growth Growth.Cover Output Set
open TriangleTree.Blade.Joint (Corner)
open Joint (endVal)
set_option synthInstance.maxHeartbeats 100000

open TriangleTree.Blade.Joint (ContinuousAtPoints)
open BridgeMotion
open Deform (Gap)

namespace Template
variable {M : Template I} {f : M.Fits μ} {D : Track I} {u d : ℝ}

structure Itinerary (M : Template I) (f : M.Fits μ) (D : Track I) where
  state : ℝ → Track I
  smooth : Track.Smooth state
  first : state 0 = M.first
  ends : state 1 = D
  bonded : ∀ u, M.Bonded f (state u)

namespace Itinerary
variable (R : Itinerary M f D)

def motion (i : Skin I) (u : ℝ) :=
  if u ≤ 1 then M.travel f i (max 0 u) else (R.state (u-1)).after M f i

theorem before (h : u ∈ Icc (0:ℝ) 1) (i : Skin I) : R.motion i u = M.travel f i u := by
  rw [motion,ite_eq_left h.2,max_eq_right h.1]

variable (a : M.Room μ)
include a

theorem cont (i : Skin I) : ContinuousAtPoints (R.motion i) := by
  intro P
  have m (u : ℝ) : (R.motion i u).f P =
      if u ≤ 1 then (M.travel f i (max 0 u)).f P else
      ((R.state (u-1)).after M f i).f P := by
    unfold motion
    split <;> rfl
  simp only [m]
  refine Continuous.if_le ((M.travel_cont f a i P).comp
      (continuous_const.max continuous_id))
    ((R.smooth.after M f i P).comp (continuous_id.sub continuous_const))
    continuous_id continuous_const ?_
  intro u e
  change u = 1 at e
  simp only [e,max_eq_right zero_le_one,sub_self,R.first,Track.enters]

theorem start (i : Skin I) (P : Point) : (R.motion i 0).f P = P := by
  rw [R.before ⟨le_rfl,zero_le_one⟩,M.travel_start f a]

theorem holds {i j : Skin I} (u : ℝ) {x : Casing.Cut I}
    (p : x ∈ (net I).corners i) (q : x ∈ (net I).corners j) :
    (R.motion i u).f (M.parked f x) = (R.motion j u).f (M.parked f x) := by
  rcases le_or_gt u 1 with l|l
  · have m : max 0 u ∈ Icc (0:ℝ) 1 := ⟨le_max_left _ _,max_le zero_le_one l⟩
    rw [motion,motion,ite_eq_left l,ite_eq_left l,← M.letgo_eq f a p m,← M.letgo_eq f a q m]
  rw [motion,motion,ite_eq_right l.not_ge,ite_eq_right l.not_ge,
    Track.carry _ _ _ a (R.bonded _) _ p,Track.carry _ _ _ a (R.bonded _) _ q]

theorem arrives (i : Skin I) (x : Casing.Cut I) (p : x ∈ (net I).corners i) :
    (R.motion i 2).f (M.parked f x) = D.location M f x := by
  have b := R.bonded 1
  rw [R.ends] at b
  rw [motion,ite_eq_right (by norm_num : ¬ (2:ℝ) ≤ 1),show (2:ℝ)-1=1 by norm_num,
     R.ends,D.carry M f a b _ p]

open Development Development.Reader

theorem distinct (b : Diagram (net I)) (h : 1 < u)
    (g : Gap (range (net I).corners) ((R.state (u-1)).location M f) d) :
    Distinct (net I) b.home (M.parked f) R.motion u d := by
  have y : Drive.positions (fun i => R.motion i u) b.home (M.parked f) =
      (R.state (u-1)).location M f := by
    funext x
    rw [Drive.positions,motion,ite_eq_right h.not_ge]
    exact Track.carry M f _ a (R.bonded _) _ (b.uses x).choose_spec
  rw [Distinct,y]
  exact g

def schedule (a : M.Room μ) {E : Placement} {y : Casing.Cut I → Point} {L : Skin I → Layer} (d : ℝ)
    (s : 0 < d) (chart : ∀ i x, x ∈ (net I).corners i →
      BridgeMotion.fits (μ^10) (thickness μ) (L i) (y x))
    (b : ∀ x, D.location M f x = E.f (y x))
    (g : Gap (range (net I).corners) y d)
    (h : Gap (range (net I).corners) (positions (μ^10) (thickness μ) y 2) d) :
    Schedule (net I) (M.parked f) R.motion (μ^10) (thickness μ) d where
  E := E
  y := y
  kind := L
  offset := pow_pos f.seam.small.1 _
  thick := (M.wrap f).R.positive
  margin := s
  line := chart
  arrival i x p := (R.arrives a i x p).trans (b x)
  start := g
  stop := h
  cont := R.cont a
  zero := R.start a
  bond _ _ u _ _ t := R.holds a u t.2 t.1

#print axioms distinct
#print axioms schedule
end Itinerary
end Template
end TriangleTree.Book.Jacket
