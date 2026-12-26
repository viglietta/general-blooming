import IntegerTrianglePosition
import SolverDeformPerturb

noncomputable section
namespace TriangleTree.Book.Jacket.Repaired
open Set Relation Growth Growth.Cover Output Casing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
open Clear.Order.Layout (Tile)
open Blade.Joint (Corner)
open scoped Classical
set_option maxHeartbeats 390000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {k : ℕ} (I : SingleCut.Instance k)

open SaddleMount SaddleMount.ExplicitNormal SaddleMount.EffectivePlane
open SaddleMount.TrianglePair SaddleMount.TrianglePair.Approx
open TriangleTree.Deform Filter Topology
open Attach Attach.Backbone in
theorem sin_open : 0 < Real.sin (angle I) := by
  have t := binding I (Crossing.Canonical.left I) (Crossing.Canonical.right I)
  have w := Clear.scaled_parameter t
  have v := Clear.chart_ok t w.1 w.2
  exact Real.sin_pos_of_pos_of_lt_pi v.1 (v.2.1.trans_lt (by linarith only [Real.pi_pos]))

variable {A B X Y U W : ℝ} {f : Site I → R}

theorem aligned_marks (a : Aligned I f A B X Y U W)
    (ord : A < B) (yn : Y ≠ 0) (wn : W ≠ 0) : (markers I).Anchored f := by
  change Deform.orient (f (false,highID I)) (f (false,lowID I)) (f (false,eastID I)) (f (false,westID I)) ≠ 0
  rw [a.high,a.low,a.east,a.west]
  simp [Deform.orient,SaddleShell.volume]
  have := (sin_open I).ne'
  exact ⟨sub_ne_zero.mpr ord.ne,wn,this,yn⟩

theorem aligned_same {q : Site I → R} (a : Aligned I f A B X Y U W)
    (s : (markers I).Same f q) : Aligned I q A B X Y U W :=
  ⟨s.2.1.trans a.low,s.1.trans a.high,s.2.2.2.trans a.west,s.2.2.1.trans a.east⟩

theorem preserved_same {P Q : Points I} (s : fixes I (remaining I) P Q)
    (v : Preserved I P Y W) : Preserved I Q Y W := by
  have l := s _ ((centers I _).mpr ⟨false,rfl⟩)
  have r := s _ ((centers I _).mpr ⟨true,rfl⟩)
  rw [left_labels] at l
  rw [right_labels] at r
  unfold Preserved
  rw [l _ (.inl rfl) false,l _ (.inr (.inl rfl)) false,l _ (.inr (.inr rfl)) false,
    r _ (.inr (.inr rfl)) false]
  exact v

theorem dense_regular (a : Aligned I f A B X Y U W)
    (ord : A < B) (yn : Y ≠ 0) (wn : W ≠ 0) (gen : General f)
    {ε : ℝ} (e : 0 < ε) :
    ∃ Q : Points I, General (lift ∘ Q) ∧ (∀ x, dist (lift (Q x)) (f x) < ε) ∧
      Preserved I Q Y W ∧ (∀ w, OnPlane Q (range (sewn I w))) := by
  obtain ⟨P,near,initial⟩ := start_positions I a ord yn wn gen
  have done (i) (hi : i ∉ remaining I) : completed I P i := by
    obtain ⟨b,rfl⟩ := (centers I i).mp hi
    exact initial.mono fun _ h => h.2 b
  obtain ⟨Q,lim,all,stay⟩ := grow_limit I gen (remaining I) P
    (fun i e => (remaining_iff I i).mp e) (initial_order I) done near
  have g : ∀ᶠ j in atTop, General (lift ∘ Q j) :=
    general_limit (q:=fun j => lift ∘ Q j) lim gen
  have c : ∀ᶠ j in atTop, ∀ x, dist (lift (Q j x)) (f x) < ε :=
    eventually_all.mpr fun x => Metric.tendsto_nhds.mp (lim x) ε e
  have u : ∀ᶠ j in atTop, ∀ t, Record I (Q j) t := eventually_all.mpr all
  obtain ⟨j,r,s,z,m⟩ := (g.and (c.and (initial.and u))).exists
  exact ⟨Q j,r,s,preserved_same I (stay j) z.1,surface I m⟩

theorem dense (a : Aligned I f A B X Y U W)
    (ord : A < B) (yn : Y ≠ 0) (wn : W ≠ 0) {ε : ℝ} (e : 0 < ε) :
    ∃ Q : Points I, General (lift ∘ Q) ∧ (∀ x, dist (lift (Q x)) (f x) < ε) ∧
      Preserved I Q Y W ∧ (∀ w, OnPlane Q (range (sewn I w))) := by
  obtain ⟨g,c,u⟩ := (markers I).removed (aligned_marks I a ord yn wn) (half_pos e)
  obtain ⟨Q,r,s,z,m⟩ := dense_regular I (aligned_same I a u) ord yn wn g (half_pos e)
  refine ⟨Q,r,fun x => ?_,z,m⟩
  exact lt_of_le_of_lt (dist_triangle _ _ _) (by simpa only [add_halves] using add_lt_add (s x) (c x))

def complex : Set (Set (Site I)) := range fun w => range (sewn I w)

theorem solid (a : Aligned I f A B X Y U W)
    (ord : A < B) (yn : Y ≠ 0) (wn : W ≠ 0) {ε d : ℝ} (e : 0 < ε) (hd : 0 < d)
    (g : Gap (complex I) f d) (ball : BoundsBall (mesh (complex I) f)) :
    ∃ Q : Points I, General (lift ∘ Q) ∧ (∀ x, dist (lift (Q x)) (f x) < ε) ∧
      Preserved I Q Y W ∧ (∀ w, OnPlane Q (range (sewn I w))) ∧
      BoundsBall (mesh (complex I) (lift ∘ Q)) ∧ Gap (complex I) (lift ∘ Q) (d/2) ∧
      ∃ H, Moves (complex I) f (lift ∘ Q) H := by
  obtain ⟨Q,r,s,z,m⟩ := dense I a ord yn wn (lt_min e (by positivity : 0 < d/4))
  have close (i) : dist ((lift ∘ Q) i) (f i) ≤ d/4 := (s i).le.trans (min_le_right _ _)
  exact ⟨Q,r,fun x => (s x).trans_le (min_le_left _ _),z,m,g.ball close ball,g.survives close,
    g.realize close⟩

#print axioms dense
#print axioms solid

end TriangleTree.Book.Jacket.Repaired
end
