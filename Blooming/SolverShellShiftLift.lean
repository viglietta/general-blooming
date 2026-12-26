import SolverShellShiftBlade
import SolverShellShiftLines
import SolverShellShiftMetric

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Rational
open BitGrid SaddlePolygon SaddleKin
open SaddleShell (sqDist)
open scoped Classical
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 512

def TripleCost (b : ℕ) (X : SaddleShell.Point) : Prop :=
  Height b X.1 ∧ Height b X.2.1 ∧ Height b X.2.2

theorem sq_cost {b : ℕ} {X Y : SaddleShell.Point} (x : TripleCost b X) (y : TripleCost b Y) :
    Height (12*b+8) (sqDist X Y) := by
  have f := ((x.1.sub y.1).pow 2).add ((x.2.1.sub y.2.1).pow 2)
  exact (f.add ((x.2.2.sub y.2.2).pow 2)).mono (by omega)

variable {b n : ℕ} {r : ℝ} {I : SingleCut.Instance n}

theorem lift_cost {R : Rail r} {x : Point} (d : Side) (hr : Height (base b) r)
    (h : RailBound (300*budget b) R) (e : PairCost (4000*budget b) x) :
    TripleCost (25000*budget b) (coords (Front.move d R 0 x)) := by
  have u := room b
  have v := budget_ge b
  have a := (Height.two.mul (hr.pow 20)).mul h.idx
  have f := a.mul (hr.pow 10)
  have g := ((Height.one.sub f).mul h.slope).add f
  have p := h.idx.add (g.mul e.1)
  have q := a.mul e.2
  have y := e.1.mono (show 4000*budget b ≤ 25000*budget b by omega)
  have z := e.2.mono (show 4000*budget b ≤ 25000*budget b by omega)
  rw [Front.move,Front.rotate,turn_origin]
  cases d
  · exact ⟨(p.add q).mono (by omega),y,z⟩
  · exact ⟨y,(p.sub q).mono (by omega),z⟩

theorem support_lift {C : DividerSpine.Chain} {x : Point}
    (hr : Height (base b) r) (h : ChainCost b C) (e : PairCost (10000*budget b) x) :
    TripleCost (25000*budget b) (coords (C.onto r x)) := by
  have u := room b
  have v := budget_ge b
  have f := h.reach.neg.mul e.2
  have g := h.reach.neg.mul e.1
  have j := (Height.one.div (hr.pow 3)).add ((hr.pow 10).mul (f.sub g))
  exact ⟨f.mono (by omega),g.mono (by omega),j.mono (by omega)⟩

structure Sampled {Z : Scheme I} (B : Board Z r) : Prop where
  row : ∀ l, ∀ v : (B.bladeL l).poly.Vertex, v.val ∈ (B.leftStrip l).samples
  col : ∀ k, ∀ v : (B.bladeR k).poly.Vertex, v.val ∈ (B.rightStrip k).samples

variable {Z : Scheme I} {S : Scale I (front (bound I)) (lever (bound I))}

theorem spatial_zero (a : Sampled (Z.board S)) (q : Blade I → ℝ) (i : Tile I)
    (v : (Z.sheet S q i).outline.Vertex) :
    TripleCost (25000*budget (bound I)) (Z.spatial S 0 i v.val) := by
  rcases i with p|l|k
  · have h : ChainCost (bound I) S.leftChain :=
      chain_cost S.left (Fintype.card_pos_iff.mpr ⟨.s⟩) (s:=1) (by norm_num)
        (radius _) Height.one (dimensions I).1
    exact support_lift (radius _) h
      (support_cost Z S p (Z.baseSheet S p).outline v)
  · have e := (strip_left Z S l).samples (a.row l v)
    exact lift_cost .left (radius _) (strip_left Z S l).rail e
  · have e := (strip_right Z S k).samples (a.col k v)
    exact lift_cost .right (radius _) (strip_right Z S k).rail e

def metric_bits (b : ℕ) := 10*(12*(25000*budget b)+8)+7

theorem margins (a : Sampled (Z.board S)) (i : Tile I) :
    (Z.planar S i).polygon.Margin (tiny (metric_bits (bound I))) := by
  apply reference_margin (b:=12*(25000*budget (bound I))+8) Z S i 0
  intro j k
  exact sq_cost (spatial_zero a (Front.finish Z S) i j) (spatial_zero a (Front.finish Z S) i k)

#print axioms spatial_zero
#print axioms margins
end FreeNet.Distributed.Twelve.ShellScale.Rational
