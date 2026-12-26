import SolverSampleBase
import SolverSampleBoundary
import SolverSampleRoll

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

namespace Clip
open Deck (Pt)
variable {d : Side} {A B C P : V} {i a K k : ℝ} {m : ℕ}

theorem face (p : d.plane i a K k A) (q : d.plane i a K k B)
    (w : d.plane i a K k C) (y : d.plane i a K k P)
    (t : 0 < area d A B C) (u : 0 ≤ area d A B P) (v : area d A C P ≤ 0)
    (h : 0 ≤ area d B C P) :
    ∃ x, Closed x ∧ P = SaddleKin.point ((Face.mk (coords A) (coords B) (coords C)).atPoint x) := by
  let H := area d A B C
  let l := area d B C P / H
  let r := -(area d A C P) / H
  have e : 1-l-r = area d A B P / H := by
    unfold l r H
    field_simp
    unfold area
    ring
  have f := (div_nonneg u t.le).trans_eq e.symm
  refine ⟨⟨l,r⟩,⟨div_nonneg h t.le,div_nonneg (neg_nonneg.mpr v) t.le,
    show l+r ≤ 1 by linarith only [f]⟩,?_⟩
  change P = SaddleKin.point (l • coords A + r • coords B + (1-l-r) • coords C)
  rw [e]
  unfold l r H
  cases d <;> simp only [Side.plane,leftPlane,rightPlane] at p q w y <;> ext <;>
    simp only [SaddleKin.point,coords,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul] <;> field_simp <;>
    simp only [area,Side.Y,Side.base,p,q,w,y] <;> ring

def test (d : Side) (A B : V) (Z : Pt) := area d A B (SaddleKin.point Z)

theorem linear : Deck.LinearTest (test d A B) := by
  intro x y e p q
  have h := congrArg (· * (d.Y A*d.base B.z-d.Y B*d.base A.z)) e
  cases d <;> simp only [test,area,Side.Y,Side.base,SaddleKin.point,Prod.fst_add,
    Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at h ⊢ <;> linarith only [h]

theorem plane : Convex ℝ {z : Pt | d.plane i a K k (SaddleKin.point z)} := by
  intro p u q v x y b c e
  change d.plane i a K k _ at u v ⊢
  cases d <;> simp only [Side.plane,leftPlane,rightPlane,SaddleKin.point,
    Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at u v ⊢ <;>
    rw [u,v] <;> linarith only [congrArg (· * i) e]

theorem cycle (d : Side) (A B P : V) : area d A B P = area d P A B := by
  unfold area
  ring

theorem swap (d : Side) (A B P : V) : area d A B P = -area d A P B := by
  unfold area
  ring

theorem weak (d : Side) {l : ℕ} (F : Fin l → V) (z : cyclic d F)
    {i j k : Fin l} (h : i ≤ j) (b : j ≤ k) : 0 ≤ area d (F i) (F j) (F k) := by
  rcases h.eq_or_lt with e|e
  · rw [e]; simp [area]
  rcases b.eq_or_lt with f|f
  · rw [f]; exact le_of_eq (by unfold area; ring)
  exact (z _ _ _ e f).le

#print axioms face
#print axioms plane

end Clip
end TriangleTree.FanSample
