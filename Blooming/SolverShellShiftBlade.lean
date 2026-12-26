import SolverShellShiftRational
import SolverShellShiftSamples
import SolverShellShiftTags

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Rational
open BitGrid SaddlePolygon SaddleMount SaddleMount.GuardChord
open SaddleMount.DividerSingleton
open scoped Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 512

variable {n b : ℕ} {I : SingleCut.Instance n} {J : Type} {r : ℝ}

def PairCost (c : ℕ) (x : Point) := Height c x.1 ∧ Height c x.2

structure StripCost (b : ℕ) (D : Strip r J) : Prop where
  radius : Height (base b) r
  rail : RailBound (300*budget b) D.toRail
  site : ∀ j, Height (base b) (D.site j)
  band : ∀ j, SmallBand (D.band j)
  shift : ∀ j, Height (60*budget b) (D.shift j)

namespace StripCost
variable {D : Strip r J} (H : StripCost b D)
include H

theorem joint {w : ℝ} (hw : Height 1 w) : PairCost (4000*budget b) (D.joint w) := by
  have u := room b
  have v := base_ge b
  have a := H.rail
  have z := H.radius
  have t := (((Height.one.div (z.pow 40)).neg).mul a.center).add hw
  have l := a.origin.add (a.slope.mul t)
  refine ⟨t.mono (by omega),?_⟩
  exact ((Height.one.div (z.pow 3)).add ((a.sign.mul (z.pow 10)).mul (l.sub t))).mono (by omega)

theorem left (j : J) : Height (100*base b) (D.l j) := by
  have := base_ge b
  exact ((H.site j).add ((H.radius.pow 24).mul
    ((H.band j).1.sub (Height.one.div (Height.numeral 32))))).mono (by omega)

theorem right (j : J) : Height (100*base b) (D.b j) := by
  have := base_ge b
  exact ((H.site j).add ((H.radius.pow 24).mul
    ((H.band j).2.add (Height.one.div (Height.numeral 32))))).mono (by omega)

theorem dot (j : J) {x : ℝ} (h : Height (100*base b) x) :
    PairCost (4000*budget b) (D.dot j x) := by
  have u := room b
  have v := base_ge b
  have e := H.site j
  have m := (Height.two.mul (H.radius.pow 20)).mul e
  have y := (H.radius.pow 20).mul ((e.pow 2).sub (H.rail.idx.pow 2))
  have c := (y.sub (m.mul e)).add (H.shift j)
  exact ⟨h.mono (by omega),(H.rail.sign.mul ((m.mul h).add c)).mono (by omega)⟩

theorem core (S : Finset J) {x : Point} (hx : x ∈ D.core S) :
    PairCost (4000*budget b) x := by
  simp only [Strip.core,Finset.mem_insert,Finset.mem_biUnion,Strip.pair,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|⟨j,_,rfl|rfl⟩
  · exact H.joint (Height.one.div Height.two)
  · exact H.joint (Height.one.div Height.two).neg
  · exact H.dot j (H.left j)
  · exact H.dot j (H.right j)

theorem one (j : J) : PairCost (4000*budget b) (D.one j) := by
  have := base_ge b
  exact H.dot j ((((H.site j).add ((H.radius.pow 24).mul (H.band j).1)).sub
    (H.radius.pow 26)).mono (by omega))

theorem two (j : J) : PairCost (4000*budget b) (D.two j) := by
  have := base_ge b
  exact H.dot j ((((H.site j).add ((H.radius.pow 24).mul (H.band j).1)).add
    (H.radius.pow 26)).mono (by omega))

theorem samples {x : Point} (hx : x ∈ D.samples) : PairCost (4000*budget b) x := by
  rcases le_or_gt D.active.card 5 with h|h
  · rw [D.samples_small h] at hx
    exact H.core _ hx
  obtain ⟨X⟩ := D.ends_exist h
  rw [D.samples_big h X,Strip.shortened,Finset.mem_insert,Finset.mem_insert] at hx
  rcases hx with rfl|rfl|hx
  · exact H.one X.first
  · exact H.two X.last
  · exact H.core _ hx

theorem vertex (v : D.sampledPolygon.poly.Vertex) : PairCost (4000*budget b) v.val :=
  H.samples (D.sampled_vertex v)

end StripCost

theorem band_cost {E F : Type} [Fintype E] [Fintype F] [SerialTag E] [SerialTag F]
    (G : Network E F) (j₀ : F) (key : E)
    (l : L (X E F)) (k : R (Y E F)) :
    SmallBand (fstBand (rect G j₀ key l k)) ∧ SmallBand (sndBand (rect G j₀ key l k)) := by
  rcases l with (i|⟨m,c⟩)|_|_|_|_|_ <;> rcases k with (j|⟨n,d⟩)|_|_|_
  · exact box_height G j₀ (.x i) (.b j)
  all_goals simp only [rect]
  all_goals try split_ifs
  all_goals try cases c
  all_goals try cases d
  all_goals simp only [wall,fstBand,sndBand,SmallBand,full,top,bot,low]
  all_goals repeat' apply And.intro
  all_goals heightCalc

variable (Z : Scheme I) (S : Scale I (front (bound I)) (lever (bound I)))

theorem wall_cost (l : Row I) (k : Col I) :
    Height (60*budget (bound I)) ((Z.board S).shift l k) := by
  have m := base_ge (bound I)
  have v := room (bound I)
  have r := radius (bound I)
  unfold Board.shift
  split
  · have h := (Z.level_le l k).trans (Nat.mul_le_mul_left _ (dimensions I).2.2)
    exact ((level_cost r (arm _) h).div (Height.numeral 40)).mono (by omega)
  · exact ((((Height.numeral 3).div (Height.numeral 128)).neg).mul (r.pow 44)).mono (by omega)

theorem strip_left (l : Row I) : StripCost (bound I) ((Z.board S).leftStrip l) := by
  refine ⟨radius _,?_,?_,?_,wall_cost Z S l⟩
  · exact rail_bound S.left (s:=1) (by norm_num) (place_pos Z.rowKey l)
      (place_le _ _) (radius _) Height.one ((place_le _ _).trans (dimensions I).1)
  · intro j
    exact index ((place_le Z.colKey j).trans (dimensions I).2.1)
  · intro j
    exact (band_cost (padded I) (selector I) (marked I) l j).2

theorem strip_right (k : Col I) : StripCost (bound I) ((Z.board S).rightStrip k) := by
  refine ⟨radius _,?_,?_,?_,fun j => wall_cost Z S j k⟩
  · exact rail_bound S.right (s:=-1) (by norm_num) (place_pos Z.colKey k)
      (place_le _ _) (radius _) Height.one.neg ((place_le _ _).trans (dimensions I).2.1)
  · intro j
    exact index ((place_le Z.rowKey j).trans (dimensions I).1)
  · intro j
    exact (band_cost (padded I) (selector I) (marked I) j k).1

#print axioms StripCost.vertex
#print axioms strip_left
#print axioms strip_right
end FreeNet.Distributed.Twelve.ShellScale.Rational
