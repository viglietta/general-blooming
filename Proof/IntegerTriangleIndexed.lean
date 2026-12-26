import IntegerTriangleDensity
import SnapInteger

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
open TriangleTree.Deform
open TriangleTree.Book.Jacket.Casing

def indexed (P : Points I) (w : Skin I) (n : V) : Quant.Triangle (Casing.Site I) :=
  let v := sewn I w
  ⟨(v .apex,P (v .apex)),(v .lo,P (v .lo)),(v .hi,P (v .hi)),n⟩

def roster (P : Points I) (n : Skin I → V) :=
  (Finset.univ.toList.map fun w => indexed I P w (n w))

theorem rows {P : Points I} (h : ∀ w, OnPlane P (range (sewn I w))) :
    ∃ n, (∀ w, (indexed I P w (n w)).Valid P) ∧
      (∀ t ∈ roster I P n, t.Valid P) ∧
      (roster I P n).length = 4 * Fintype.card (Tag I) + 4 ∧
      ∀ w, indexed I P w (n w) ∈ roster I P n := by
  unfold OnPlane at h
  choose n h using h
  have v (w) : (indexed I P w (n w)).Valid P :=
    ⟨rfl,rfl,rfl,h w _ (mem_range_self Corner.apex) _ (mem_range_self Corner.lo),
      h w _ (mem_range_self Corner.apex) _ (mem_range_self Corner.hi)⟩
  refine ⟨n,v,?_,?_,?_⟩
  · intro t m
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp m
    exact v w
  · rw [roster,List.length_map,Finset.length_toList,Finset.card_univ]
    exact Cover.size I
  exact fun w => List.mem_map.mpr ⟨w,by simp,rfl⟩

theorem scaled {P : Points I} (h : General (lift ∘ P)) :
    ∀ z : ℝ, 0 < z → General (fun i => z • lift (P i)) := by
  intro z pos i d
  rw [Grid.four_dilation (fun j => lift (P j))]
  exact mul_ne_zero (pow_pos pos _).ne' (h _ d)

theorem indexed_integer {A B X Y U W : ℝ} {f : Casing.Site I → R}
    (a : Aligned I f A B X Y U W)
    (ord : A < B) (yn : Y ≠ 0) (wn : W ≠ 0) {ε d : ℝ} (e : 0 < ε) (hd : 0 < d)
    (g : Gap (Repaired.complex I) f d) (ball : BoundsBall (mesh (Repaired.complex I) f)) :
    ∃ (Q : Points I) (n : Skin I → V),
      (∀ x, dist (lift (Q x)) (f x) < ε) ∧ Preserved I Q Y W ∧
      (∀ z : ℝ, 0 < z → General (fun i => z • lift (Q i))) ∧
      (∀ w, (indexed I Q w (n w)).Valid Q) ∧
      (roster I Q n).length = 4 * Fintype.card (Tag I) + 4 ∧
      (∀ w, indexed I Q w (n w) ∈ roster I Q n) ∧
      BoundsBall (mesh (Repaired.complex I) (lift ∘ Q)) ∧
      Gap (Repaired.complex I) (lift ∘ Q) (d/2) ∧
      FileFor (roster I Q n) Q := by
  obtain ⟨Q,r,s,z,m,b,l,_⟩ := Repaired.solid I a ord yn wn e hd g ball
  obtain ⟨n,v,u,t,j⟩ := rows I m
  exact ⟨Q,n,s,z,scaled I r,v,t,j,b,l,file_for u (scaled I r)⟩

#print axioms indexed_integer

end TriangleTree.Book.Jacket.Repaired
end
