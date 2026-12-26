import IntegerTriangleSchedule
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

variable {k : ℕ} {I : SingleCut.Instance k} {μ : ℝ} {C : Casing I μ}
    {Q : Skin I → ℝ → Placement}
    {S t d M g v c u : ℝ}

variable (blocks : SharedMotion I Q) (hold : SameCorners C Q)
    (D : Diagram (net I)) (a : C.Closed) (m : 0 < M) (n : 0 < g) (e : C.extent M)
    (l : Gap (Casing.complex I) C.position g)

include blocks hold D a n e l

theorem early (h : Early (net I) (C.position ∘ sew I) (fun i => Q i u) v c u)
    (pos : 0 ≤ c*u) :
    Nonempty (Early (repairedNet I) (C.position ∘ sew I) (fun i => Q i u) v
      (c / rateDiv I M g) u) := by
  refine ⟨h.fixed,h.at_root,h.above,h.still,h.blocks,?_,?_⟩
  · apply retained I (fun i x => dist ((Q i u).f ((C.position ∘ sew I) x))
      ((C.position ∘ sew I) x) ≤ v*u) _ h.speed
    intro p j
    rw [show Q (Rim.strip p.1 j) u = _ from blocks u p j]
  intro tag good
  have q : Drive.positions (fun i => Q i u) tag (C.position ∘ sew I) =
      initial D C Q u := funext fun x => follows blocks hold D u _ _ (good x)
  rw [q,div_mul_eq_mul_div]
  exact (travels blocks hold D u).margin a n e l
    (h.margin D.home (fun x => (D.uses x).choose_spec)) pos

theorem middle (h : Distinct (net I) D.home (C.position ∘ sew I) Q u d) (pos : 0 ≤ d) :
    Distinct (repairedNet I) (disk I).home (C.position ∘ sew I) Q u (d / rateDiv I M g) := by
  have q : Drive.positions (fun i => Q i u) (disk I).home (C.position ∘ sew I) =
      initial D C Q u := funext fun x => follows blocks hold D u _ _ ((disk I).uses x).choose_spec
  rw [Distinct,q]
  exact (travels blocks hold D u).margin a n e l h pos

structure Route (C : Casing I μ) (v c d : ℝ) where
  offset : ℝ
  thickness : ℝ
  Q : Skin I → ℝ → Placement
  schedule : Schedule (repairedNet I) (C.position ∘ sew I) Q offset thickness d
  early : ∀ u ∈ Ioc (0:ℝ) 1, Nonempty
    (Early (repairedNet I) (C.position ∘ sew I) (fun i => Q i u) v c u)
  middle : I.canReverse → ∀ u ∈ Ioc (1:ℝ) 2,
    Distinct (repairedNet I) (disk I).home (C.position ∘ sew I) Q u d

include m in
theorem route (W : Schedule (net I) (C.position ∘ sew I) Q S t d)
    (layer : blockwise I W.kind)
    (rate : 0 < c)
    (h : ∀ u ∈ Ioc (0:ℝ) 1, Nonempty
      (Early (net I) (C.position ∘ sew I) (fun i => Q i u) v c u))
    (b : I.canReverse → ∀ u ∈ Ioc (1:ℝ) 2,
      Distinct (net I) D.home (C.position ∘ sew I) Q u d) :
    Nonempty (Route C v (c / rateDiv I M g) (d / rateDiv I M g)) := by
  refine ⟨S,t,Q,reschedule blocks hold D W a m n e l layer,?_,?_⟩
  · intro u w
    obtain ⟨z⟩ := h u w
    exact early blocks hold D a n e l z (mul_nonneg rate.le w.1.le)
  exact fun y _ w => middle blocks hold D a n e l (b y _ w) W.margin.le

#print axioms route
end TriangleTree.Book.Jacket.Repaired
end
