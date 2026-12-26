import SolverBookRegular
import SolverBookProduct

noncomputable section
namespace TriangleTree.Book.Attach
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress Finset
open scoped Classical
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 512

open SaddleKin (Side point coords V)
open SaddleMount.DividerPose (Pivot)
open SaddleShell (Placement mix3 sqDist Point)
open Balance.Zigzag

section
variable {J : Type} (L : J → Pivot) (h : ∀ j, Regular (L j))

def productMap (l : List J) (p : Point) := coords (product L l (point p))

theorem productMap_cons (j : J) (l : List J) :
    productMap L (j::l) = (h j).place.f ∘ productMap L l := rfl

theorem productMap_nil : productMap L [] = id := rfl

def productPlace (h : ∀ j, Regular (L j)) (l : List J) : Placement where
  f := productMap L l
  cont := by
    induction l with
    | nil => rw [productMap_nil]; exact continuous_id
    | cons j l ih =>
      rw [productMap_cons L h]
      exact (h j).place.cont.comp ih
  rigid p q := by
    induction l with
    | nil => simp only [productMap_nil,id_eq]
    | cons j l ih =>
      rw [productMap_cons L h,Function.comp_apply,Function.comp_apply,(h j).place.rigid]
      exact ih
  affine p q u := by
    induction l with
    | nil => simp only [productMap_nil,id_eq]
    | cons j l ih =>
      simp only [productMap_cons L h j l,Function.comp_apply,ih,(h j).place.affine]

theorem productPlace_eval (l : List J) (p : V) :
    (productPlace L h l).f (coords p) = coords (product L l p) := rfl
end

variable {n : ℕ} {r σ : ℝ} {α c : Cut n → ℝ}
    (C : Balance.Chain n) (d : Side)

theorem Angles.regular (r : ℝ) (w : Angles σ α c) (k : Cut n) :
    Regular (hingeTurn C d r σ α c k) := by
  unfold hingeTurn
  refine ⟨drive_norm _ _ _ _ _ _,?_,?_⟩
  · rw [(drive_circle _ _ _ _ _ _).1,(drive_circle _ _ _ _ _ _).2]
    exact w.circle k
  rw [(drive_circle _ _ _ _ _ _).2]
  exact w.cos k

variable {X : Type} [DecidableEq X] (e : X ≃ Fin n)

def wingPlace (r : ℝ) (w : Angles σ α c) (x : X) : Placement :=
  productPlace (hingeTurn C d r σ α c) (w.regular C d r) (incoming e x)

theorem wingPlace_eval (w : Angles σ α c) (x : X) (p : V) :
    (wingPlace C d e r w x).f (coords p) = coords (wingMove e C d r σ α c x p) := rfl

#print axioms wingPlace
end TriangleTree.Book.Attach
