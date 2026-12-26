import SolverContactRadiusAxes
import SolverAxisTag
import SolverVectorLive

namespace FiniteDrawing.FiniteZero.ContactRadius.Axes
open Complexity Bridge.Workspace LeanCanny.ETR Set Thom
open Bridge.Emit (ones)
open SectionTerms (locus)
open scoped Classical
noncomputable section

def index (d j i : ℕ) := Radix.get (SignHash.width d) j i
def point {n : ℕ} (d : ℕ) (A : Fin n → Poly) (j : ℕ) (i : Fin n) :=
  rootAt d (A i).coeff (index d j i.val)
def valid {n : ℕ} (d : ℕ) (A : Fin n → Poly) (j : ℕ) :=
  ∀ i, occupied d (A i).coeff (modulus d (A i).coeff) (index d j i.val)
def used {n : ℕ} (P : Term) (d : ℕ) (A : Fin n → Poly) (j : ℕ) :=
  valid d A j ∧ point d A j ∈ locus n P

theorem cover {n d : ℕ} {A : Fin n → Poly} {z : Fin n → ℝ}
    (nz : ∀ i, A i ≠ 0) (dp : ∀ i, natDegree (A i) ≤ d)
    (root : ∀ i, (A i).eval (z i) = 0) :
    ∃ j < Param.tagBound n d, valid d A j ∧ point d A j = z := by
  let lab (i : Fin n) := label d (A i).coeff (modulus d (A i).coeff) (z i)
  let digits (i : ℕ) := if h : i < n then lab ⟨i,h⟩ else 0
  have small : ∀ i < n, digits i < SignHash.width d := by
    intro i hi
    unfold digits
    rw [dite_eq_left hi]
    exact root_label_lt _ _ _
  let j := Radix.pack (SignHash.width d) n digits
  have get (i : Fin n) : index d j i.val = lab i := by
    unfold index j
    rw [Radix.get_pack _ _ _ (Param.width_pos d) small _ i.isLt]
    unfold digits
    rw [dite_eq_left i.isLt]
  have rt (i) : value d (A i).coeff (z i) = 0 := by
    rw [← eval_value (dp i)]
    exact root i
  exact ⟨j,Radix.pack_lt _ _ _ (Param.width_pos d) small,fun i => ⟨_,rt i,(get i).symm⟩,
    funext fun i => rootAt_eq (coeff_ne (nz i) (dp i)) (rt i) (get i).symm⟩

variable {X : Type} {s : X → Word} {n d j : X → ℕ} {P : X → Term}
    {A : ∀ x, Fin (n x) → Poly}

structure Atlas (s : X → Word) (n d : X → ℕ) (P : X → Term)
    (A : ∀ x, Fin (n x) → Poly) : Prop where
  dim : Space s (fun x => ones (n x))
  poly : Space s (fun x => (P x).toData.toBits)
  degree : Short s d
  coeff : Companion.Family s A
  nz : ∀ x i, A x i ≠ 0
  bound : ∀ x i, natDegree (A x i) ≤ d x
  meets : ∀ x, ∀ z ∈ locus (n x) (P x), ∃ y ∈ pathComponentIn (locus (n x) (P x)) z,
    ∀ i, (A x i).eval (y i) = 0

theorem atlas (hn : Space s (fun x => ones (n x)))
    (hp : Space s (fun x => (P x).toData.toBits)) :
    ∃ d A, Atlas s n d P A := by
  obtain ⟨d,hd,A,ok,nz,b,m⟩ := equations hn hp
  exact ⟨d,A,hn,hp,hd,ok,nz,b,m⟩

namespace Atlas
variable (h : Atlas s n d P A)
include h

theorem hits (x : X) (z) (hz : z ∈ locus (n x) (P x)) :
    ∃ j < Param.tagBound (n x) (d x), used (P x) (d x) (A x) j ∧
      JoinedIn (locus (n x) (P x)) z (point (d x) (A x) j) := by
  obtain ⟨y,hy,roots⟩ := h.meets x z hz
  obtain ⟨j,lt,v,e⟩ := cover (h.nz x) (h.bound x) roots
  exact ⟨j,lt,⟨v,e.symm ▸ pathComponentIn_subset hy⟩,e.symm ▸ hy⟩

theorem lift {Y : Type} {t : Y → Word} (x : Y → X) (ctx : Space t (fun y => s (x y))) :
    Atlas t (n ∘ x) (d ∘ x) (P ∘ x) (fun y => A (x y)) := by
  refine ⟨h.dim.lift x ctx,h.poly.lift x ctx,h.degree.lift x ctx,?_,
    fun y => h.nz (x y),fun y => h.bound (x y),fun y => h.meets (x y)⟩
  intro Z u y i link hi
  exact h.coeff (x ∘ y) (ctx.lift y link) hi

theorem valid_space (hj : Short s j) :
    Space s (fun x => [decide (valid (d x) (A x) (j x))]) := by
  apply (Short.all_Fin (Short.ofUnary h.dim) (fun x i => occupied (d x) (A x i).coeff
    (modulus (d x) (A x i).coeff) (index (d x) (j x) i.val)) (by
    intro Y t x i ctx hi
    have g := h.lift x ctx
    have indexShort := (width_space g.degree).radixGet (hj.lift x ctx) hi
    exact (Companion.Family.get (P:=fun y => A (x y)) g.coeff i hi).root_occupied g.degree
      (fun y => g.bound y (i y)) (fun y => g.nz y (i y)) indexShort)).change
  intro x
  simp only [List.cons.injEq,and_true]
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  rfl

theorem reader (hj : Short s j) (ok : ∀ x, valid (d x) (A x) (j x)) :
    VectorRead (n:=n) s (fun x => point (d x) (A x) (j x)) := by
  intro Y t x i ctx hi
  have g := h.lift x ctx
  have indexShort := (width_space g.degree).radixGet (hj.lift x ctx) hi
  exact ⟨LevelCode.ofIndex (Companion.Family.get (P:=fun y => A (x y)) g.coeff i hi) g.degree indexShort
    (fun y => g.nz y (i y)) (fun y => g.bound y (i y)) (fun y => ok (x y) (i y))⟩

end Atlas
#print axioms atlas
#print axioms Atlas.reader
#print axioms Atlas.valid_space
end
end FiniteDrawing.FiniteZero.ContactRadius.Axes
