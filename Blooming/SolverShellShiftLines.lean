import SolverShellShiftForms

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Rational
open BitGrid DividerSpine SaddlePolygon SaddlePolygon.Boundary
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 512

variable {b n i m : ℕ} {r s : ℝ} {C D : Chain}

structure ChainCost (b : ℕ) (C : Chain) : Prop where
  count : C.n ≤ b
  width : Height (40*budget b) C.w
  intercept : ∀ i ≤ C.n, Height (70*budget b) (C.I i)
  slope : ∀ i ≤ C.n, Height (231*budget b) (DividerSpine.slope C.I i)
  step : ∀ i < C.n, Height (230*budget b) (DividerSpine.step C.I i)

theorem chain_cost (S : Space r n) (hn : 0 < n) (sg : s*s=1)
    (hr : Height (base b) r) (hs : Height 0 s) (h : n ≤ b) :
    ChainCost b (S.chain hn sg) := by
  have u := room b
  refine ⟨(Nat.sub_le _ _).trans h, (hr.pow 40).mono (by omega),?_,?_,?_⟩
  · intro j hj
    change j ≤ n-1 at hj
    exact (aim hr hs (show j ≤ b by omega)).mono (by omega)
  · intro j hj
    change j ≤ n-1 at hj
    exact rail_slope hr hs (by omega : j ≤ b)
  · intro j hj
    change j < n-1 at hj
    exact (increment hr hs (show j+1 ≤ b by omega)).mono (by omega)

theorem budget_ge (b : ℕ) : 1000 ≤ budget b := by
  have e := room b
  have u := base_ge b
  omega

theorem FormCost.rev {a : ℕ} {L : Form} (h : FormCost a L) : FormCost a L.rev :=
  ⟨h.1.neg,h.2.1.neg,h.2.2.neg⟩

theorem FormCost.swap {a : ℕ} {L : Form} (h : FormCost a L) : FormCost a L.swap :=
  ⟨h.2.1,h.1,h.2.2⟩

namespace ChainCost
variable (h : ChainCost b C)
include h

theorem reach : Height (40*budget b) C.T :=
  (Height.one.div h.width).mono (by omega)

theorem low : Height (100*budget b) (C.lo 0) := by
  have u := room b
  have v := budget_ge b
  exact ((step_center (Nat.zero_le b)).sub (h.width.div Height.two)).mono (by omega)

theorem high (hi : i ≤ C.n) : Height (100*budget b) (C.hi i) := by
  have u := room b
  have v := budget_ge b
  exact ((step_center (hi.trans h.count)).add (h.width.div Height.two)).mono (by omega)

theorem start : Height (110*budget b) C.start :=
  ((h.intercept 0 (Nat.zero_le _)).neg.div h.reach).mono (by omega)

theorem span : Height (220*budget b) C.span := by
  have := budget_ge b
  exact (h.low.sub h.start).mono (by omega)

theorem adjustment (hi : i < C.n) : Height (400*budget b) (C.adjust i) := by
  have u := room b
  have v := budget_ge b
  have l := hi.le.trans h.count
  have x := (h.step i hi).mul ((step_pitch l).sub h.width)
  exact (((Height.one.div Height.two).add (x.div (Height.numeral 4))).div (step_mid l)).mono
    (by omega)

theorem last : Height (100*budget b) C.last := h.high le_rfl

theorem finish : Height (410*budget b) C.finish := by
  have := budget_ge b
  exact ((h.intercept _ le_rfl).sub ((h.slope _ le_rfl).mul h.last)).mono (by omega)

theorem rise : Height (560*budget b) C.rise := by
  have := budget_ge b
  have a := (Height.numeral 4).div (Height.numeral 5)
  have e := (Height.numeral 9).div (Height.numeral 10)
  exact ((h.finish.add (a.mul h.reach)).div (h.last.sub e)).mono (by omega)

theorem divider (A : Cuts C m) (j : Fin m) : FormCost (1200*budget b) (A.divider j) := by
  have := budget_ge b
  have e := A.within j
  have l : A.mark j + 1 ≤ C.n := e
  exact ⟨((h.slope _ l).add (h.adjustment e)).mono (by omega),h.reach.neg.mono (by omega),
    ((h.intercept _ l).neg.sub (Height.one.div Height.two)).mono (by omega)⟩

theorem line (A : Cuts C m) (k : ℕ) (j : DividerSpine.Code C m) :
    FormCost (1200*budget b) (A.line k j) := by
  have := budget_ge b
  rcases j with (j|j)|(_|j)
  · have l := Nat.le_of_lt_succ j.isLt
    exact ⟨(h.slope _ l).neg.mono (by omega),h.reach.mono (by omega),
      (h.intercept _ l).mono (by omega)⟩
  · have l := j.isLt.le
    have t := (h.step _ j.isLt).div Height.two
    exact ⟨((h.slope _ l).neg.sub t).mono (by omega),h.reach.mono (by omega),
      ((h.intercept _ l).add (t.mul (h.high l))).mono (by omega)⟩
  · exact ⟨h.rise.neg.mono (by omega),h.reach.neg.mono (by omega),
      ((h.rise.mul h.last).sub h.finish).mono (by omega)⟩
  · rw [Cuts.line]
    split
    · exact h.divider A j
    · exact (h.divider A j).rev

theorem test_cost (g : ChainCost b D) (A : Cuts C m) (B : Cuts D m)
    (p : DividerTree.Support m) (j : Test C D m) :
    FormCost (1200*budget b) (test A B p j) := by
  have := budget_ge b
  rcases j with (j|j)|(_|_)
  · exact h.line A _ j
  · exact (g.line B _ j).swap
  · exact ⟨h.span.mono (by omega),g.span.mono (by omega),
      ((h.span.neg.mul h.low).sub (g.span.mul h.start)).mono (by omega)⟩
  · exact ⟨Height.one.neg.mono (Nat.zero_le _),Height.one.neg.mono (Nat.zero_le _),
      ((Height.numeral 17).div (Height.numeral 10)).mono (by omega)⟩
end ChainCost

variable {I : SingleCut.Instance n}
  (Z : Scheme I) (S : Scale I (front (bound I)) (lever (bound I)))

theorem support_cost (p : DividerTree.Support (groups I)) (P : Outline (Z.support S p))
    (i : P.Vertex) :
    Height (10000*budget (bound I)) i.val.1 ∧ Height (10000*budget (bound I)) i.val.2 := by
  have h : ChainCost (bound I) S.leftChain :=
    chain_cost S.left (Fintype.card_pos_iff.mpr ⟨.s⟩) (s:=1) (by norm_num) (radius _) Height.one (dimensions I).1
  have g : ChainCost (bound I) S.rightChain :=
    chain_cost S.right (Fintype.card_pos_iff.mpr ⟨.g⟩) (s:=-1) (by norm_num) (radius _) Height.one.neg (dimensions I).2.1
  have v := budget_ge (bound I)
  obtain ⟨x,y⟩ := outline_cost (Z.constraint S p) P (Z.support_convex S p)
    (Z.contact S p) (Z.valid_line S p)
    (fun j => h.test_cost g (Z.rowCuts S) (Z.colCuts S) p j.val) i
  exact ⟨x.mono (by omega),y.mono (by omega)⟩

#print axioms chain_cost
#print axioms support_cost
end FreeNet.Distributed.Twelve.ShellScale.Rational
