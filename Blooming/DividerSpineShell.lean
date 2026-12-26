import DividerSpineLaunch
import DividerMotionDrawing
import DividerMotionValence

noncomputable section
namespace FreeNet.Distributed.Twelve.Scheme
open SaddleShell SaddleShell.DividerMotion Real
open scoped Classical
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r D μ δ ε : ℝ}
    {Z : Scheme I} {S : Scale I r D}
namespace Launch.Track
variable {L : Z.Launch S} (T : L.Track)

theorem initial_pt (i : Tile I) (z : SaddlePolygon.Point) :
    (Z.transport T.A.get i).f (Z.spatial S (Front.finish Z S) i z) =
      Z.shifted S (bent I L.σ) (Front.dial r (home I)) i z := by
  have a := T.A.moving_zone T.initial i z
  rw [moving,DividerMotion.run_zero] at a
  exact a

theorem initial_support (p : DividerTree.Support (groups I)) (P : Point) :
    (Z.transport T.A.get (.inl p)).f P =
      SaddleKin.coords (Z.follow S (bent I L.σ) p (SaddleKin.point P)) := by
  have a := T.A.moving_support T.initial p P
  rw [moving,DividerMotion.run_zero] at a
  exact a

variable (g : T.A.build.Good μ L.η δ)

def shell := T.A.routing.shell g T.landing

theorem initial_front (i : Tile I) (X : Point) :
    X ∈ (g.tree.plate i).front ↔ ∃ z ∈ Z.zone S i,
      Z.shifted S (bent I L.σ) (Front.dial r (home I)) i z = X := by
  change X ∈ (g.plate i).front ↔ _
  rw [g.front,T.A.start_front]
  simp only [T.initial_pt]

theorem counted (i : Tile I) : (g.tree.plate i).n+1 ≤ 12 :=
  (g.count i).trans_le (T.A.count i)

theorem twelve (d : (T.shell g).layout.Face) :
    (vertices ((T.shell g).polygon d)).ncard ≤ 12 := by
  rw [DividerTree.Slabs.Actual.exact_degree g (T.shell g)]
  exact (T.shell g).twelve (T.counted g) d

theorem linear :
    Fintype.card (T.shell g).layout.Face ≤ 14 * (1 + 2*groups I + Fintype.card (Blade I)) :=
  (T.shell g).linear (T.counted g)

theorem folded (h : L.σ ≤ π/3) : g.tree.Safe 0 := g.safe (T.start_safe h)

theorem flat (h : L.σ ≤ π/3) : g.tree.Safe 1 := g.safe (T.finish_safe h)

theorem strict (h : L.σ ≤ π/3) : (T.shell g).StrictDrawing :=
  (T.shell g).strict (T.folded g h) (T.flat g h)

theorem bloom (yes : I.canReverse) : (T.shell g).ExactBloom :=
  (T.shell g).bloom (fun u hu => g.safe (T.safe yes u hu))

theorem valence (h : L.σ ≤ π/3) (P : Point) :
    {d | P ∈ (T.shell g).polygon d}.ncard ≤ 4 :=
  ((T.shell g).valence g.physical (T.folded g h) P).2

end Launch.Track

theorem realize (Z : Scheme I) (S : Scale I r D) (he : 0 < ε) (hd : 0 < δ) :
    ∃ L : Z.Launch S, L.σ ≤ ε ∧ L.σ ≤ π/3 ∧
    ∃ T : L.Track, ∃ μ, ∃ g : T.A.build.Good μ L.η δ,
      let X := T.shell g
      g.tree.Safe 0 ∧ g.tree.Safe 1 ∧ X.StrictDrawing ∧
      (∀ d, (vertices (X.polygon d)).ncard ≤ 12) ∧
      (∀ P, {d | P ∈ X.polygon d}.ncard ≤ 4) ∧
      Fintype.card X.layout.Face ≤ 14 * (1 + 2*groups I + Fintype.card (Blade I)) ∧
      (I.canReverse → X.ExactBloom) := by
  obtain ⟨L,hL⟩ := Z.launch S (lt_min he (show 0 < π/3 by positivity))
  obtain ⟨a,b⟩ := le_min_iff.mp hL
  obtain ⟨T⟩ := L.track
  obtain ⟨μ,g⟩ := T.A.build.scale L.pos hd
  exact ⟨L,a,b,T,μ,g,T.folded g b,T.flat g b,T.strict g b,T.twelve g,T.valence g b,
    T.linear g,T.bloom g⟩

#print axioms realize
#print axioms Launch.Track.initial_front
end FreeNet.Distributed.Twelve.Scheme
