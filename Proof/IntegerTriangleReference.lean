import IntegerTriangleNominal
import IntegerTriangleIndexed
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

variable {α : Type} [Fintype α] {K : Set (Set α)} {p : α → Point}

theorem chart_place {U : Point → Point} (b : Fill.Blend U)
    {u : α → ℝ} (e : total u = 1) : U (place p u) = place (U ∘ p) u := by
  let g := fun x => U x - U 0
  have scaling (a : ℝ) (x : Point) : g (a • x) = a • g x := by
    have t := b a (1-a) (by ring) x 0
    simp only [smul_zero,add_zero] at t
    unfold g
    rw [t,smul_sub,sub_smul,one_smul]
    abel
  have adding (x y) : g (x+y) = g x + g y := by
    have t := b (1/2) (1/2) (by norm_num) x y
    calc
      _ = (2:ℝ) • g ((1/2:ℝ) • x + (1/2:ℝ) • y) := by
        rw [← scaling,← smul_add,smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul]
      _ = _ := by
        unfold g
        rw [t]
        module
  let L : Point →ₗ[ℝ] Point := ⟨⟨g,adding⟩,scaling⟩
  have f := map_sum L (fun i => u i • p i) Finset.univ
  simp only [map_smul] at f
  change U (place p u) - U 0 = ∑ i, u i • (U (p i) - U 0) at f
  simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul] at f
  unfold total at e
  rw [e,one_smul] at f
  exact sub_left_injective f

theorem chart_surface {U : Point ≃ₜ Point} (b : Fill.Blend U)
    {d : ℝ} (hd : 0 < d) (gap : Gap K p d) (ball : BoundsBall (mesh K p)) :
    BoundsBall (mesh K (U ∘ p)) ∧ ∃ t > 0, Gap K (U ∘ p) t := by
  have h : Moves K p (U ∘ p) U := fun _ _ e => chart_place b e
  constructor
  · rw [← h.image]
    exact ball.map U
  apply exists_gap
  intro u v i j ne e f eq
  rw [← chart_place b e,← chart_place b f] at eq
  have a := gap u v i j ne e f
  rw [U.injective eq,dist_self] at a
  exact hd.not_ge a

variable {k : ℕ} (I : SingleCut.Instance k) {μ : ℝ} (C : Casing I μ)

theorem reference (a : C.Closed) {U : Point ≃ₜ Point} (b : Fill.Blend U) :
    BoundsBall (mesh (Repaired.complex I) (U ∘ C.position)) ∧
    ∃ t > 0, Gap (Repaired.complex I) (U ∘ C.position) t := by
  obtain ⟨ball,_,p,g⟩ := nominal I C a
  exact chart_surface b p g ball

open SaddleMount SaddleMount.ExplicitNormal SaddleMount.EffectivePlane
open SaddleMount.TrianglePair SaddleMount.TrianglePair.Approx

theorem indexed_reference (a : C.Closed) {U : Point ≃ₜ Point} (b : Fill.Blend U)
    {A B X Y Z W : ℝ} (c : Aligned I (U ∘ C.position) A B X Y Z W)
    (ord : A < B) (yn : Y ≠ 0) (wn : W ≠ 0) :
    ∃ d > 0, ∀ ε > 0, ∃ (Q : Points I) (n : Skin I → V),
      (∀ x, dist (lift (Q x)) (U (C.position x)) < ε) ∧ Preserved I Q Y W ∧
      (∀ z : ℝ, 0 < z → General (fun i => z • lift (Q i))) ∧
      (∀ w, (indexed I Q w (n w)).Valid Q) ∧
      (roster I Q n).length = 4 * Fintype.card (Tag I) + 4 ∧
      (∀ w, indexed I Q w (n w) ∈ roster I Q n) ∧
      BoundsBall (mesh (Repaired.complex I) (lift ∘ Q)) ∧
      Gap (Repaired.complex I) (lift ∘ Q) (d/2) ∧
      FileFor (roster I Q n) Q := by
  obtain ⟨ball,_,pos,g⟩ := reference I C a b
  exact ⟨_,pos,fun _ e => indexed_integer I c ord yn wn e pos g ball⟩

#print axioms reference
#print axioms indexed_reference
end TriangleTree.Book.Jacket.Repaired
end
