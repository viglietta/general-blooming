import DividerSingleton
import DividerCertificate
import DistributedGrid
import PolygonBoundaryOutput

noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleMount SaddleMount.GuardChord SaddleMount.DividerSingleton SaddlePolygon
open scoped Classical

variable {J : Type} {r : ℝ}

structure Rail (r : ℝ) where
  s : ℝ
  i : ℝ
  I : ℝ
  A : ℝ
  u : ℝ
  sign : s*s = 1
  row : |i| ≤ 1/r
  intercept : |I| ≤ 2/r
  slope : |A| ≤ 2*r^39
  lo : 1 ≤ u
  hi : u ≤ 501/500

def ordinaryOffset (r : ℝ) := -(3/128)*r^44

structure Strip (r : ℝ) (J : Type) extends Rail r where
  small : Pair.Small r
  site : J → ℝ
  band : J → Band
  shift : J → ℝ
  active : Finset J
  first : ∀ j, 1 ≤ site j
  last : ∀ j, site j ≤ 1/r
  sep : ∀ j k, j ≠ k → site j+1 ≤ site k ∨ site k+1 ≤ site j
  bands : ∀ j, FreeNet.bounded (band j)
  offset : ∀ j ∈ active, shift j = ordinaryOffset r ∨
    ∃ w : ℝ, 0 < w ∧ w ≤ r^44 ∧ shift j = w/40
  live : active.Nonempty
  budget : Fits active (fun j => shift j = ordinaryOffset r ∧ (band j).lo = (band j).hi)

namespace Strip
variable (D : Strip r J)

def joint (w : ℝ) := attachment r D.s D.I D.A (-GuardChord.reach r*D.u+w)
def h (j : J) := r^20*((D.site j)^2-D.i^2)
def slopeAt (j : J) := 2*r^20*D.site j
def chordAt (j : J) := chord (D.h j) (D.slopeAt j) (D.site j) (D.shift j)
def l (j : J) := GuardChord.left r (D.site j) (D.band j).lo
def b (j : J) := GuardChord.right r (D.site j) (D.band j).hi
def dot (j : J) (x : ℝ) := (D.chordAt j).graph D.s x
def pair (j : J) : Finset Point := {D.dot j (D.l j),D.dot j (D.b j)}
def core (S : Finset J) : Finset Point :=
  insert (D.joint (1/2)) (insert (D.joint (-(1/2))) (S.biUnion D.pair))
def short (j : J) := D.shift j = ordinaryOffset r ∧ (D.band j).lo = (D.band j).hi

def Strike (j : J) (P : Point) :=
  (∃ t Y, (D.band j).Contains t ∧ |Y| ≤ 1 ∧ P.1 = D.site j + r^24*t + r^28*Y) ∧
  Crossing r (D.shift j) (D.s*P.2 - (D.h j + D.slopeAt j*(P.1-D.site j)))

theorem site_abs (j : J) : |D.site j| ≤ 1/r := by
  rw [abs_of_pos (lt_of_lt_of_le zero_lt_one (D.first j))]
  exact D.last j

theorem exists_hit {j : J} (hj : j ∈ D.active) : ∃ P, D.Strike j P := by
  obtain ⟨e,ok⟩ : ∃ e, Crossing r (D.shift j) e := by
    rcases D.offset j hj with h|⟨w,hw,hb,h⟩
    · exact ⟨0,.ordinary h (by rw [abs_zero]; positivity)⟩
    · exact ⟨w,.guard w hw hb h (by linarith) hb⟩
  let x := D.site j + r^24*(D.band j).lo
  let y := D.h j + D.slopeAt j*(x-D.site j)
  refine ⟨(x,D.s*(y+e)),⟨_,0,⟨le_rfl,(D.band j).ordered⟩,by norm_num,by simp [x]⟩,?_⟩
  change Crossing r (D.shift j) (D.s*(D.s*(y+e))-y)
  rwa [← mul_assoc,D.sign,one_mul,add_sub_cancel_left]

theorem pair_inside {G : Finset Point} {j : J} {P : Point}
    (left : D.dot j (D.l j) ∈ G) (right : D.dot j (D.b j) ∈ G)
    (atH : D.joint (1/2) ∈ G) (hit : D.Strike j P) :
    P ∈ interior (convexHull ℝ (G : Set Point)) := by
  obtain ⟨⟨t,Y,⟨lt,th⟩,hY,hx⟩,z⟩ := hit
  apply in_blade (f:=D.chordAt j) (s:=D.s) (a:=D.l j) (b:=D.b j) (H:=D.joint (1/2))
    (x:=P.1) (z:=P.2) left right atH
  exact (cap_removed D.small D.sign D.intercept D.slope (D.first j) (D.last j)
    (saddle_bound D.small D.row (D.site_abs j)) (tangent_bound D.small (D.site_abs j))
    D.lo D.hi (by norm_num : |(1:ℝ)/2| ≤ 1/2)
    (abs_le.mp (D.bands j).1).1 (D.bands j).2 lt th hY hx z).2

def one (j : J) := D.dot j (early r (D.site j) (D.band j).lo)
def two (j : J) := D.dot j (late r (D.site j) (D.band j).lo)

theorem as_hit {j : J} {P : Point} (sh : D.short j) (h : D.Strike j P) :
    Hit r D.i (D.site j) (D.band j).lo D.s P.1 P.2 := by
  obtain ⟨⟨t,Y,⟨a,b⟩,c,d⟩,e⟩ := h
  have ht : t = (D.band j).lo := le_antisymm (b.trans sh.2.ge) a
  subst t
  refine ⟨⟨Y,c,d⟩,?_⟩
  unfold tangent
  rw [chord_at,add_zero]
  cases e with
  | ordinary _ err => exact err
  | guard w pos _ off _ _ =>
    have n := sh.1
    unfold ordinaryOffset at n
    linarith only [n,off,pos,pow_pos D.small.pos 44]

theorem as_sample {j : J} (sh : D.short j) :
    D.chordAt j = sample r D.i (D.site j) := by
  rw [chordAt,sh.1]
  rfl

theorem short_inside {G : Finset Point} {j k : J} {P : Point}
    (sj : D.short j) (sk : D.short k) (gap : D.site j + 1 ≤ D.site k)
    (first : D.one j ∈ G) (last : D.two k ∈ G) (edge : D.joint (1/2) ∈ G)
    (hit : D.Strike j P ∨ D.Strike k P) :
    P ∈ interior (convexHull ℝ (G : Set Point)) := by
  have st : Stations r D.i (D.site j) (D.site k) (D.band j).lo (D.band k).lo :=
    ⟨D.row,D.first j,gap,D.last k,(D.bands j).1,(D.bands k).1⟩
  have hu := (two_singletons D.small st D.sign D.intercept D.slope D.lo D.hi
    (by norm_num : |(1:ℝ)/2| ≤ 1/2) (hit.imp (D.as_hit sj) (D.as_hit sk))).2
  unfold one dot at first
  unfold two dot at last
  rw [D.as_sample sj] at first
  rw [D.as_sample sk] at last
  apply interior_mono _ hu
  apply convexHull_mono
  intro p hp
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp
  rcases hp with rfl|rfl|rfl
  · exact first
  · exact last
  · exact edge

#print axioms short_inside
end Strip
end FreeNet.Distributed.Twelve
