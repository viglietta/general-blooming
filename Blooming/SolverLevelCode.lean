import SolverSignTupleChoose
import SolverBandChoice

namespace Bridge.Workspace
open Complexity FiniteDrawing.FiniteZero Thom
open Emit (ones)
noncomputable section

variable {X : Type} {s : X → Word} {a b : X → ℝ}

structure LevelCode (s : X → Word) (a : X → ℝ) where
  p : X → Poly
  d : X → ℕ
  j : X → ℕ
  coeff : PolyAccess s p
  degree : Short s d
  slot : Short s j
  nz : ∀ x, p x ≠ 0
  bound : ∀ x, natDegree (p x) ≤ d x
  spec : ∀ x, HasLabel (d x) (p x) (j x) (a x)

namespace LevelCode

def lift (A : LevelCode s a) {Y : Type} {u : Y → Word} (x : Y → X)
    (ctx : Space u (fun y => s (x y))) : LevelCode u (a ∘ x) :=
  ⟨_,_,_,A.coeff.lift x ctx,A.degree.lift x ctx,A.slot.lift x ctx,
    fun y => A.nz (x y),fun y => A.bound (x y),fun y => A.spec (x y)⟩

theorem read (A : LevelCode s a) (x : X) :
    rootAt (A.d x) (A.p x).coeff (A.j x) = a x :=
  ((hasLabel_iff (A.bound x) (A.nz x) _).mp (A.spec x)).2.symm

theorem zero (A : LevelCode s a) (x : X) : (A.p x).eval (a x) = 0 :=
  (A.spec x).1

def ofIndex {p : X → Poly} {d j : X → ℕ}
    (hp : PolyAccess s p) (hd : Short s d) (hj : Short s j)
    (nz : ∀ x, p x ≠ 0) (dp : ∀ x, natDegree (p x) ≤ d x)
    (occ : ∀ x, occupied (d x) (p x).coeff (Thom.modulus (d x) (p x).coeff) (j x)) :
    LevelCode s (fun x => rootAt (d x) (p x).coeff (j x)) :=
  ⟨p,d,j,hp,hd,hj,nz,dp,fun x => (hasLabel_iff (dp x) (nz x) _).mpr ⟨occ x,rfl⟩⟩

variable {q : X → Poly} {D : X → ℕ}

def interior (b : ∀ x, BandChoice.Interval (q x)) (hq : PolyAccess s q) (hd : Short s D)
    (dp : ∀ x, natDegree (q x) ≤ D x)
    (lo : Short s (fun x => (Param.cutIndex (D x) (q x) ⟨(b x).val.lo,(b x).val.lo_root⟩).val))
    (hi : Short s (fun x => (Param.cutIndex (D x) (q x) ⟨(b x).val.hi,(b x).val.hi_root⟩).val)) :
    LevelCode s (fun x => BandChoice.point (b x)) :=
  ofIndex (BandSample.access hq hd dp) (BandChoice.bound_space hq hd dp)
    (BandChoice.index_space (b:=b) hq hd dp lo hi)
    (fun x => BandSample.nonzero (BandChoice.live (b x)))
    (fun x => BandChoice.refined_degree (q x)) (fun x => (BandChoice.selected (b x)).1)

end LevelCode

#print axioms LevelCode.interior
end
end Bridge.Workspace
