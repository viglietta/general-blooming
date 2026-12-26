import PolygonRational
import Rig

noncomputable section
namespace SaddlePolygon
open FreeNet SaddleMount

def RationalBand (I : Band) := RatVal I.lo ∧ RatVal I.hi

theorem gate_rational {E : Type} (g : Gate E) (i : E) {B : Band} (h : g.band i = some B) :
    RationalBand B := by
  classical
  cases g <;> simp only [Gate.band] at h
  all_goals try split_ifs at h
  all_goals cases h
  all_goals simp only [RationalBand,full]; constructor <;> polyRat

theorem box_rational {E V : Type} (G : Network E V) (j₀ : V) (l : L E) (k : R V) :
    RationalBand (fstBand (G.rect j₀ l k)) ∧ RationalBand (sndBand (G.rect j₀ l k)) := by
  classical
  cases l <;> cases k <;> simp only [Network.rect]
  case x.b i j =>
    cases hb : (G.gate j).band i with
    | none =>
      simp only [fstBand,sndBand,RationalBand,full]
      repeat' apply And.intro
      all_goals polyRat
    | some B =>
      refine ⟨?_,gate_rational _ _ hb⟩
      cases G.pos j i <;> simp only [fstBand,bad,low,RationalBand] <;> constructor <;> polyRat
  all_goals try split
  all_goals simp only [fstBand,sndBand,RationalBand,full,top,bot,low]
  all_goals repeat' apply And.intro
  all_goals polyRat

theorem intercept_rat {i a m k : ℝ} (hi : RatVal i) (ha : RatVal a)
    (hm : RatVal m) (hk : RatVal k) : RatVal (SaddleKin.intercept i a m k) := by
  unfold SaddleKin.intercept SaddleKin.D
  polyRat

theorem slopes_rat {n T : ℝ} {I : ℕ → ℝ} (hn : RatVal n) (ht : RatVal T)
    (hi : ∀ i, RatVal (I i)) (j : ℕ) : RatVal (SaddleKin.slopes n T I j) := by
  induction j with
  | zero => exact RatVal.zero
  | succ j ih =>
    cases j with
    | zero => exact RatVal.zero
    | succ i =>
      rw [SaddleKin.slopes]
      refine ih.plus (((hi _).minus (hi _)).div ?_)
      unfold SaddleKin.stop
      polyRat

variable {E V : Type}

structure RationalLayout (d : Layout E V) : Prop where
  r : RatVal d.r
  im : RatVal d.imax
  jm : RatVal d.jmax
  row : ∀ l, RatVal (d.row l)
  col : ∀ k, RatVal (d.col k)
  A : ∀ l, RatVal (d.A l)
  B : ∀ k, RatVal (d.B k)

theorem rational_axis {r : ℝ} (h : Pair.Small r) (q : RatVal r) (d : SaddleKin.Side)
    (i : ℕ) : RatVal ((d.mount (SaddleKin.Bridge.scale h)).A i) := by
  simp only [SaddleKin.Side.mount,SaddleKin.chain]
  apply slopes_rat
  · polyRat
  · polyRat
  intro k
  unfold SaddleKin.chartI
  apply intercept_rat
  · polyRat
  · polyRat
  · cases d <;> simp only [SaddleKin.Side.base] <;> polyRat
  · polyRat

theorem rational_rig [Fintype E] [Fintype V] : RationalLayout (rig E V) := by
  have q : RatVal (rho E V) := by
    simp only [rho,paper,size]
    polyRat
  exact ⟨q,RatVal.natural _,RatVal.natural _,fun _ => RatVal.natural _,
    fun _ => RatVal.natural _,fun l => rational_axis (tiny E V) q .left (num l),
    fun k => rational_axis (tiny E V) q .right (num k)⟩

theorem rational_support {p : Pair} {h k i : ℝ} {J : Band}
    (hl : RatVal p.L) (hd : RatVal p.D) (hh : RatVal h) (hk : RatVal k)
    (hi : RatVal i) (hj : RationalBand J) (t : Fin 3) :
    RatLine (support p h k i J t) := by
  obtain ⟨a,b⟩ := hj
  unfold support
  split_ifs <;> simp only [RatLine,Pair.g] <;> constructor <;> polyRat

variable {d : Layout E V} (q : RationalLayout d) (G : Network E V) (j₀ : V)

include q

theorem rational_row (l : L E) (j : R V × Fin 3) :
    RatLine (rowLines d G j₀ l j) := by
  have hr := q.r
  have hi := q.row l
  have hj := q.col j.1
  apply rational_support _ _ _ _ _ (box_rational G j₀ l j.1).2
  all_goals simp only [Layout.build,Pair.mount]; polyRat

theorem rational_col (k : R V) (i : L E × Fin 3) :
    RatLine (colLines d G j₀ k i) := by
  have hr := q.r
  have hi := q.row i.1
  have hj := q.col k
  apply rational_support _ _ _ _ _ (box_rational G j₀ i.1 k).1
  all_goals simp only [Layout.build,Pair.mount]; polyRat

#print axioms SaddlePolygon.rational_rig

end SaddlePolygon
