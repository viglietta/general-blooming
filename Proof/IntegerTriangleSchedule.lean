import IntegerTriangleBlocks
noncomputable section
namespace TriangleTree.Book.Jacket.Repaired
open Set Relation Growth Growth.Cover Output Casing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
open Clear.Order.Layout (Tile)
open Blade.Joint (Corner)
open SaddleShell SaddleMount.TrianglePair.Flip
open TriangleTree.Deform
open scoped Classical
set_option maxHeartbeats 390000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open Development Development.Reader BridgeMotion
open TriangleTree.Blade.Joint (inverse)
open TriangleTree.Blade (source_cancel)

variable {k : ℕ} {I : SingleCut.Instance k} {μ : ℝ} {C : Casing I μ}
    {Q : Skin I → ℝ → Placement}
    {S t d M g : ℝ}

def SameCorners (C : Casing I μ) (Q : Skin I → ℝ → Placement) :=
  ∀ u, ∀ i j x, x ∈ (net I).corners i → x ∈ (net I).corners j →
    (Q i u).f (C.position (sew I x)) = (Q j u).f (C.position (sew I x))

def SharedMotion (I : SingleCut.Instance k) (Q : Skin I → ℝ → Placement) :=
  ∀ u, blockwise I (fun i => Q i u)

variable (blocks : SharedMotion I Q) (hold : SameCorners C Q)
    (D : Diagram (net I))
    (W : Schedule (net I) (C.position ∘ sew I) Q S t d)

def initial (D : Diagram (net I)) (C : Casing I μ) (Q : Skin I → ℝ → Placement) (u : ℝ) :=
  Drive.positions (fun i => Q i u) D.home (C.position ∘ sew I)

include blocks hold in
theorem follows (u : ℝ) :
    ∀ i x, x ∈ (repairedNet I).corners i →
      (Q i u).f (C.position (sew I x)) = initial D C Q u x := by
  apply retained I (fun i x => (Q i u).f (C.position (sew I x)) = initial D C Q u x)
  · intro p j
    rw [show Q (Rim.strip p.1 j) u = _ from blocks u p j]
  intro i x h
  exact hold u _ _ x h (D.uses x).choose_spec

include blocks hold in
theorem travels (u : ℝ) : MovesTogether C (initial D C Q u) := by
  intro p
  refine ⟨Q (Rim.strip p.1 0) u,?_⟩
  intro x y
  obtain ⟨j,r⟩ := held I p x y
  have e := hold u _ _ _ (D.uses _).choose_spec r
  refine e.trans ?_
  rw [projects,show Q (Rim.strip p.1 j) u = _ from blocks u p j]

include blocks W in
theorem arrives_at (p : Changed I) (x y : Bool) :
    (Q (Rim.strip p.1 0) 2).f (C.position (panel I p x y)) = W.E.f (W.y (lifted I p x y)) := by
  obtain ⟨j,h⟩ := held I p x y
  have q := W.arrival _ _ h
  rw [Function.comp_apply,projects,show Q (Rim.strip p.1 j) 2 = _ from blocks 2 p j] at q
  exact q

include blocks W in
theorem station : MovesTogether C W.y := by
  intro p
  refine ⟨Attach.compose (inverse W.E) (Q (Rim.strip p.1 0) 2),?_⟩
  intro x y
  change _ = Blade.source W.E ((Q _ _).f _)
  rw [arrives_at blocks W,source_cancel]

include blocks W in
theorem lowered (layer : blockwise I W.kind) :
    MovesTogether C (BridgeMotion.positions S t W.y 2) := by
  intro p
  obtain ⟨Q₀,e⟩ := station blocks W p
  refine ⟨Attach.compose (pose S t (W.kind (Rim.strip p.1 0)) 2) Q₀,?_⟩
  intro x y
  obtain ⟨j,w⟩ := held I p x y
  have a := W.line _ _ w
  rw [layer p j] at a
  change Dock.last _ _ _ _ = (BridgeMotion.pose _ _ _ _).f (Q₀.f _)
  rw [← e,at_point W.offset W.thick a]

include blocks hold W in
def reschedule (a : C.Closed) (m : 0 < M) (n : 0 < g) (e : C.extent M)
    (l : Gap (Casing.complex I) C.position g) (layer : blockwise I W.kind) :
    Schedule (repairedNet I) (C.position ∘ sew I) Q S t (d / rateDiv I M g) where
  E := W.E
  y := W.y
  kind := W.kind
  offset := W.offset
  thick := W.thick
  margin := div_pos W.margin (rate_pos I m n)
  line := retained I (fun i x => BridgeMotion.fits S t (W.kind i) (W.y x))
    (fun p j => by rw [layer p j]) W.line
  arrival := retained I (fun i x => (Q i 2).f ((C.position ∘ sew I) x) = W.E.f (W.y x))
    (fun p j => by rw [show Q (Rim.strip p.1 j) 2 = _ from blocks 2 p j]) W.arrival
  start := (station blocks W).margin a n e l W.start W.margin.le
  stop := (lowered blocks W layer).margin a n e l W.stop W.margin.le
  cont := W.cont
  zero := W.zero
  bond i _ u _ x t :=
    (follows blocks hold D u _ x t.2).trans (follows blocks hold D u i x t.1).symm

#print axioms reschedule
end TriangleTree.Book.Jacket.Repaired
end
