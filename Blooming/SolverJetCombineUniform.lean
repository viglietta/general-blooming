import SolverJetCombine

namespace Bridge.Workspace.JetFamily
open Complexity ConvexUnfolding FiniteDrawing.FiniteZero.Thom
open Param (AxisAccess Consistent BivarNZ)
open ScaleFamily (d)
open Emit (ones)
noncomputable section

variable {X : Type} {s : X → Word} {n M N B : X → ℕ}
    {g : ∀ x, Fin (n x) → Polar.Table}

structure Request (M N : X → ℕ) (g : ∀ x, Fin (n x) → Polar.Table) where
  file : X
  axis : Fin (n file)
  r : ℕ
  l : ℕ
  hr : r ≤ d (M file) (N file) (g file axis)
  hl : l ≤ d (M file) (N file) (g file axis)

def request (s : X → Word) (w : X → ℕ) (p : Request M N g) :=
  pairWords (s p.file) (pairWords (ones p.axis.val)
    (pairWords (counter (w p.file) p.r) (counter (w p.file) p.l)))

def LocalCuts (s : X → Word) (M N B : X → ℕ) (g : ∀ x, Fin (n x) → Polar.Table) :=
  ∀ {Y : Type} {u : Y → Word} (x : Y → X) (i : ∀ y, Fin (n (x y))) {r l : Y → ℕ},
    Space u (fun y => s (x y)) → Short u (fun y => (i y).val) → Short u r → Short u l →
      (∀ y, r y ≤ d (M (x y)) (N (x y)) (g (x y) (i y))) →
      (∀ y, l y ≤ d (M (x y)) (N (x y)) (g (x y) (i y))) →
      ∃ P : Y → Poly, PolyAccess u P ∧
        ∀ y, P y ≠ 0 ∧ natDegree (P y) ≤ B (x y) ∧
          ∀ t, (P y).eval t ≠ 0 → Branch.Gap (d (M (x y)) (N (x y)) (g (x y) (i y)))
            (atLevel (M (x y)) (g (x y) (i y))) t (r y) (l y)

theorem uniform (hn : Space s (fun x => ones (n x))) (hN : Short s N)
    (build : LocalCuts s M N B g) :
    ∃ q : ∀ x, Fin (n x) → ℕ → ℕ → Poly,
      PairAccess s M N g q ∧ ∀ x, Valid (M x) (N x) (B x) (g x) (q x) := by
  obtain ⟨w,hw,big⟩ := hN.indexWidth
  let src : Request M N g → Word := request s w
  have read : Space src (fun p => pairWords (s p.file) (pairWords (ones p.axis.val)
      (pairWords (counter (w p.file) p.r) (counter (w p.file) p.l)))) := Space.id _
  have len (p : Request M N g) : d (M p.file) (N p.file) (g p.file p.axis) < 2^(w p.file) :=
    (ScaleFamily.d_le _ _ _).trans_lt (big _)
  have hr := Short.unfield read.sndField.sndField.fstField (fun p => p.hr.trans_lt (len p))
  have hl := Short.unfield read.sndField.sndField.sndField (fun p => p.hl.trans_lt (len p))
  obtain ⟨P,hp,ok⟩ := build Request.file Request.axis read.fstField
    (Short.ofUnary read.sndField.fstField) hr hl Request.hr Request.hl
  let q (x : X) (i : Fin (n x)) (r l : ℕ) : Poly :=
    if h : r ≤ d (M x) (N x) (g x i) ∧ l ≤ d (M x) (N x) (g x i)
    then P ⟨x,i,r,l,h.1,h.2⟩ else 1
  have get (x : X) (i : Fin (n x)) (r l : ℕ)
      (a : r ≤ d (M x) (N x) (g x i)) (b : l ≤ d (M x) (N x) (g x i)) :
      q x i r l = P ⟨x,i,r,l,a,b⟩ := dite_eq_left ⟨a,b⟩
  refine ⟨q,?_,?_⟩
  · intro Y u x i r l ctx hi hr hl a b
    let p (y : Y) : Request M N g := ⟨x y,i y,r y,l y,a y,b y⟩
    have access : Space u (fun y => src (p y)) := ctx.pair
      ((Space.onesOfShort hi (hn.lift x ctx) (fun y => (i y).isLt.le)).pair
        ((hr.field (hw.lift x ctx)).pair (hl.field (hw.lift x ctx))))
    rw [show (fun y => q (x y) (i y) (r y) (l y)) = fun y => P (p y) from
      funext fun y => get _ _ _ _ (a y) (b y)]
    exact hp.lift p access
  · intro x
    constructor
    · intro i r a l b
      rw [get _ _ _ _ a b]
      exact (ok ⟨x,i,r,l,a,b⟩).1
    · intro i r a l b
      rw [get _ _ _ _ a b]
      exact (ok ⟨x,i,r,l,a,b⟩).2.1
    · intro i r a l b
      rw [get _ _ _ _ a b]
      exact (ok ⟨x,i,r,l,a,b⟩).2.2

theorem aggregate (hn : Space s (fun x => ones (n x))) (hM : Short s M) (hN : Short s N)
    (hB : Short s B) (hg : AxisAccess s g) (nz : ∀ x i, BivarNZ (M x) (N x) (g x i))
    (build : LocalCuts s M N B g) :
    let D := fun x => bound (n x) (M x) (N x) (B x)
    Short s D ∧ ∃ C : X → Poly, PolyAccess s C ∧ ∀ x, C x ≠ 0 ∧ natDegree (C x) ≤ D x ∧
      ∀ I : Set ℝ, IsOpen I → (∀ t ∈ I, (C x).eval t ≠ 0) →
        Consistent (M x) (fun i => d (M x) (N x) (g x i)) (g x) I := by
  obtain ⟨q,hq,ok⟩ := uniform hn hN build
  obtain ⟨hD,hC,law⟩ := combine hn hM hN hB hg hq nz ok
  exact ⟨hD,_,hC,law⟩

#print axioms aggregate
end
end Bridge.Workspace.JetFamily
