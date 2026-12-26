import SolverSampleLifts
import SolverSampleSafe

noncomputable section
namespace TriangleTree.Book.Clear
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin (V Side coords)
open SaddleMount
open Crossing FanSample
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

open Comparisons Comparisons.Wing
variable {n : ℕ} {I : SingleCut.Instance n} {r δ : ℝ}
    {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}
    {v : Blade I → ℝ} {P Q : V}

open Attach Deck
variable {f g : Face}

theorem turn_inj {d h : V} {x : ℝ}
    (e : SaddleKin.turn d h x P = SaddleKin.turn d h x Q) : P = Q := by
  have b := SaddleKin.isometry d h P Q x
  rw [e] at b
  simp only [SaddleKin.sq,SaddleKin.dot,SaddleKin.sub,sub_self,mul_zero,add_zero] at b
  ext <;> nlinarith only [b,sq_nonneg (P.x-Q.x),sq_nonneg (P.y-Q.y),sq_nonneg (P.z-Q.z)]

namespace Triangle
variable {m : ℕ} {C : Chart m} {i j : Fin (m+1)}

theorem ordered (p : Triangle C i P) (q : Triangle C j P) (lt : i < j) :
    Shared (C.chain.face i) (C.chain.face j) P P := by
  obtain ⟨x,⟨a,b,c⟩,u⟩ := p
  obtain ⟨y,⟨_,d,e⟩,w⟩ := q
  have eq : (C.chain.face i).atPoint x = (C.chain.face j).atPoint y :=
    congrArg coords (u.symm.trans w)
  obtain ⟨k,l,n,t⟩ := (C.contact lt b d e).mp eq
  let U := vertices (C.chain.face i) ∩ vertices (C.chain.face j)
  have f : coords C.apex ∈ convexHull ℝ U :=
    subset_convexHull ℝ _ ⟨.inl rfl,.inl rfl⟩
  have h : coords P = x.a • coords C.apex + (1-x.a) • coords (C.sample i) := by
    rw [u]
    change (C.triangle i).atPoint x = _
    simp [Chart.triangle,Face.atPoint,k]
  refine ⟨rfl,?_⟩
  rw [h]
  rcases t with z|z
  · rw [show x.a = 1 by linarith only [l,n,z],one_smul,sub_self,zero_smul,add_zero]
    exact f
  have g : C.before j = C.sample i := by
    induction j using Fin.cases with
    | zero => exact (Nat.succ_ne_zero i.val z.symm).elim
    | succ j => rw [C.before_succ,show j.castSucc = i from Fin.ext (Nat.succ.inj z)]
  have s : coords (C.sample i) ∈ convexHull ℝ U :=
    subset_convexHull ℝ _ ⟨.inr (.inr rfl),.inr (.inl (congrArg coords g.symm))⟩
  exact convex_convexHull ℝ U f s a (by linarith only [b,c]) (by ring)

theorem collision (p : Triangle C i P) (q : Triangle C j Q) (e : P = Q) :
    Shared (C.chain.face i) (C.chain.face j) P Q := by
  subst Q
  rcases lt_trichotomy i j with a|a|a
  · exact p.ordered q a
  · subst j
    exact ⟨rfl,by rw [Set.inter_self]; exact p.mem⟩
  exact (q.ordered p a).symm

end Triangle

theorem Plate.meet {m : ℕ} {C : Balance.Chain m} {d : Side} {q : V}
    (a : Plate C d r q f) (b : Plate C d r q g) (s : 0 < r) (y : beyond C d r q)
    (u : coords P ∈ convexHull ℝ (vertices f)) (v : coords P ∈ convexHull ℝ (vertices g)) :
    Shared f g P P := by
  refine ⟨rfl,?_⟩
  rcases a with ⟨i,e⟩|e <;> rcases b with ⟨j,k⟩|k <;>
    rw [e] at u <;> rw [k] at v <;> rw [e,k]
  · exact page_page _ d s u v
  · exact page_hub _ d s y u v
  · rw [Set.inter_comm]
    exact page_hub _ d s y v u
  rwa [Set.inter_self]

#print axioms Plate.meet
#print axioms Triangle.collision
#print axioms turn_inj
end TriangleTree.Book.Clear
