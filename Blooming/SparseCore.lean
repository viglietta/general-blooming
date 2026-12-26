import MountHinge
import Numbered

noncomputable section
namespace SaddleMount
open FreeNet

variable {E V : Type}

def coreL (F : Grid E V) (l : L E) : Set (ℝ × ℝ) :=
  {v | 0 ≤ v.1 ∧ v.1 ≤ F.jmax+1 ∧ v.2 ≤ F.r^6 ∧ ∀ k, (F.face l k).lower v.1 ≤ v.2}

def coreR (F : Grid E V) (k : R V) : Set (ℝ × ℝ) :=
  {v | 0 ≤ v.1 ∧ v.1 ≤ F.imax+1 ∧ -(F.r^6) ≤ v.2 ∧ ∀ l, v.2 ≤ (F.face l k).upper v.1}

def sparseEnds (M H : ℝ) {ι : Type} (tips : ι → Bool → ℝ × ℝ) :
    Bool ⊕ (ι × Bool) → ℝ × ℝ
  | .inl b => (if b then M else 0,H)
  | .inr (i,b) => tips i b

def seedsL (F : Grid E V) (l : L E) :=
  Set.range (sparseEnds (F.jmax+1) (F.r^6)
    (fun k : {k // (F.face l k).tested = true} => (F.face l k.val).tipL))

def seedsR (F : Grid E V) (k : R V) :=
  Set.range (sparseEnds (F.imax+1) (-(F.r^6))
    (fun l : {l // (F.face l k).tested = true} => (F.face l.val k).tipR))

end SaddleMount
