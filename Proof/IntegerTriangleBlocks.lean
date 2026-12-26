import IntegerTriangleCutSplit
import SolverBookHingePositive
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
open SaddleMount.TrianglePair
open Development

variable {k : ℕ} (I : SingleCut.Instance k)

theorem held (p : Changed I) (x y : Bool) :
    ∃ j, lifted I p x y ∈ (net I).corners (Rim.strip p.1 j) := by
  have a : ∃ t, lifted I p x y ∈ Flip.half (lifted I p) false t := by
    cases x <;> cases y
    · exact ⟨0,.inl rfl⟩
    · exact ⟨0,.inr (.inl rfl)⟩
    · exact ⟨1,.inr (.inr rfl)⟩
    exact ⟨0,.inr (.inr rfl)⟩
  obtain ⟨j,w⟩ := a
  refine ⟨Casing.orient (select I p.1).1 j,?_⟩
  rw [actual]
  change _ ∈ range (tape I false (Rim.strip p.1 _))
  rw [cut_paired I p,Casing.twice]
  exact w

theorem retained (P : Skin I → Casing.Cut I → Prop)
    (same : ∀ p : Changed I, ∀ j, P (Rim.strip p.1 j) = P (Rim.strip p.1 0))
    (h : ∀ i x, x ∈ (net I).corners i → P i x) :
    ∀ i x, x ∈ (repairedNet I).corners i → P i x := by
  rintro (t|⟨q,j⟩) x hx
  · apply h
    rw [actual,← covers]
    exact hx
  change x ∈ range (labels I (Rim.strip q j)) at hx
  cases e : switchSide I q
  · apply h
    rw [actual]
    rwa [unchanged I e] at hx
  let p : Changed I := ⟨q,e⟩
  change x ∈ range (tape I true (Rim.strip p.1 j)) at hx
  rw [cut_paired I p] at hx
  obtain ⟨b,c,rfl⟩ := half_support _ hx
  obtain ⟨i,w⟩ := held I p b c
  change P (Rim.strip p.1 j) _
  rw [same p j,← same p i]
  exact h _ _ w

def blockwise {α : Type} (F : Skin I → α) : Prop :=
  ∀ p : Changed I, ∀ j, F (Rim.strip p.1 j) = F (Rim.strip p.1 0)

variable {I} {μ : ℝ} {C : Casing I μ}

def MovesTogether (C : Casing I μ) (f : Casing.Cut I → Point) : Prop :=
  ∀ p : Changed I, ∃ Q : Placement, ∀ x y,
    f (lifted I p x y) = Q.f (C.position (panel I p x y))

def rateDiv (I : SingleCut.Instance k) (M g : ℝ) :=
  Flip.drop (Fintype.card (Casing.Cut I)) (Fintype.card (Changed I)) (Flip.loss g M)

theorem rate_pos (I : SingleCut.Instance k) {M g : ℝ} (m : 0 < M) (v : 0 < g) :
    0 < rateDiv I M g := by
  let _ : Nonempty (Casing.Cut I) := ⟨.inl (false,lowID I)⟩
  unfold rateDiv Flip.drop Flip.loss
  positivity

theorem rigid (Q : Placement) : Fill.Blend Q.f := by
  intro a b w x y
  rw [show a = 1-b by linarith only [w]]
  exact Q.affine x y b

theorem MovesTogether.margin {f : Casing.Cut I → Point} (z : MovesTogether C f)
    (a : C.Closed) {M g d : ℝ} (v : 0 < g) (e : C.extent M)
    (gap : Gap (Casing.complex I) C.position g)
    (m : Gap (range (net I).corners) f d) (hd : 0 ≤ d) :
    Gap (range (repairedNet I).corners) f (d / rateDiv I M g) := by
  let _ : Nonempty (Casing.Cut I) := ⟨.inl (false,lowID I)⟩
  let b := diagonal_data I C a
  have o (p : Changed I) :
      (b p).s • f (lifted I p false false) + (b p).t • f (lifted I p true true) =
      (b p).s • f (lifted I p false true) + (b p).t • f (lifted I p true false) := by
    obtain ⟨Q,w⟩ := z p
    rw [w,w,w,w,← rigid Q _ _ (b p).full,← rigid Q _ _ (b p).full]
    exact congrArg _ (b p).meet
  let m' : ∀ p, Centre (lifted I p) f false :=
    fun p => ⟨_,_,(b p).left,(b p).right,(b p).full,o p⟩
  have radius (x) : ‖C.position x‖ ≤ M := by
    simp only [Prod.norm_def,max_le_iff,Real.norm_eq_abs]
    exact (e x).coords
  have u := (splits I).ratios b gap v radius
  have m₀ := (e (false,lowID I)).nonneg
  have y : 0 ≤ Flip.loss g M := by unfold Flip.loss; positivity
  rw [← before] at m
  rw [← after]
  exact ((split_cut I).uniform m' u).gap m hd y

#print axioms MovesTogether.margin
end TriangleTree.Book.Jacket.Repaired
end
