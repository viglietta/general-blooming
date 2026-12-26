import IntegerTriangleInsertion
import QuantStable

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
open SaddleMount.TrianglePair.Approx.Quant
open TriangleTree.Deform

variable {e B p h : ℕ} {f : Site I → R} {g : Points I}

def Close (P g : Points I) (h : ℕ) :=
  ∀ x, err (lift (P x)) (lift (g x)) ≤ step h ^ 2

def toll (B p : ℕ) := Quant.cost (Grid.marginBits B p) (B+3)

theorem separation (t : Piece I) :
    let b := firstCover I t
    let x : Site I := (b,pick I t)
    let y : Site I := (!b,pick I t)
    let a : Site I := (b,firstID I t)
    let c : Site I := (!b,firstID I t)
    let d : Site I := (b,secondID I t)
    let l : Site I := (!b,secondID I t)
    Four.distinct (x,a,d,c) ∧ Four.distinct (x,a,d,l) ∧ Four.distinct (y,c,l,x) := by
  obtain ⟨u,v,w,_⟩ := card I t
  simp [Four.distinct,u,v,w,u.symm,v.symm,w.symm]

theorem insert_close (t : Piece I) (P : Points I) (h₀ : localStep I t)
    (m : Record I P ((half I).parent (tag I t)))
    (h₁ : Grid.Robust e B p f g) (h₂ : Close I P g (h+toll B p)) :
    ∃ Q, Close I Q g h ∧ Record I Q (tag I t) ∧
      ∀ x ≠ pick I t, ∀ b, Q (b,x) = P (b,x) := by
  obtain ⟨a,b,c,d,hc⟩ := adjacent I t P h₀ m
  let C := base I t P a b c d
  let u := firstCover I t
  let A : Site I := (u,firstID I t)
  let B' : Site I := (u,secondID I t)
  let D : Site I := (!u,firstID I t)
  let E : Site I := (!u,secondID I t)
  let X : Site I := (u,pick I t)
  let Y : Site I := (!u,pick I t)
  let H := h+toll B p
  let z := proposal (g A) (g B') (g D) (g E) (g X) (g Y) H
  have t₀ : Acc H C (Tagged.quad (lift ∘ g) A B' D E) :=
    ⟨h₂ A,h₂ B',h₂ D,h₂ E,hc⟩
  obtain ⟨a₁,a₂,a₃⟩ := separation I t
  obtain ⟨good,errx,erry,_,_⟩ := propose_pair (k:=h) (K:=H) h₁ a₁ a₂ a₃ t₀ le_rfl
  refine ⟨addPair I t P C z,?_,next_record I t P a b c d z hc good,
    fun _ n _ => unaffected I n⟩
  rintro ⟨l,x⟩
  by_cases w : x = pick I t
  · subst x
    rcases (show l = u ∨ l = !u from by cases l <;> cases u <;> decide) with rfl|rfl
    · rw [addPair,ite_eq_left rfl,ite_eq_left (by rfl)]
      exact errx
    rw [addPair,ite_eq_left rfl,ite_eq_right (show (!u) ≠ u by cases u <;> decide)]
    exact erry
  rw [unaffected I (e:=(l,x)) w]
  exact (h₂ _).trans (step2_down (by omega))

#print axioms separation
#print axioms insert_close

end TriangleTree.Book.Jacket.Repaired
end
