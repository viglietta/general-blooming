import SolverBandCodes
import SolverBandPin
import SolverReach

namespace Bridge.Workspace.Param
open FiniteDrawing.FiniteZero Thom Sweep LeanCanny.ETR Set
open SectionTerms (locus onVector)
open SingleCut SourceSpace Complexity
open Emit (ones)
noncomputable section

def imageEdge {V W : Type} (f : V → W) (e : V → V → Prop) (x y : W) :=
  ∃ a b, f a = x ∧ f b = y ∧ e a b

theorem reach_image {V W : Type} {f : V → W} (inj : Function.Injective f)
    (e : V → V → Prop) (i j : V) :
    Reach (imageEdge f e) (f i) (f j) ↔ Reach e i j := by
  constructor
  · intro r
    suffices ∀ x y, Reach (imageEdge f e) x y →
        ∀ a b, f a = x → f b = y → Reach e a b from this _ _ r _ _ rfl rfl
    intro x y p
    induction p with
    | refl =>
      intro a b l r
      rw [inj (l.trans r.symm)]
      exact .refl _
    | step edge _ ih =>
      intro a b l r
      obtain ⟨u,v,hu,hv,h⟩ := edge
      rw [inj (l.trans hu.symm)]
      exact .step h (ih _ _ hv r)
  · intro r
    induction r with
    | refl => exact .refl _
    | step h _ ih => exact .step ⟨_,_,rfl,rfl,h⟩ ih

structure Query where
  n : ℕ
  P : Term
  h : Term
  src : Fin n → ℝ
  dst : Fin n → ℝ
  compact : IsCompact (locus n P)
  start : src ∈ locus n P
  goal : dst ∈ locus n P

def Query.path (r : Query) := JoinedIn (locus r.n r.P) r.src r.dst

structure SweepData (r : Query) where
  M : ℕ
  N : ℕ
  D : ℕ
  q : Poly
  g : Fin r.n → Polar.Table
  atlas : Atlas r.P r.h M N g q
  le : natDegree q ≤ D
  a : q.eval (onVector r.n r.h r.src) = 0
  b : q.eval (onVector r.n r.h r.dst) = 0
  w : ℕ
  fits : nodeBound r.n N D ≤ 2^w

namespace SweepData
variable {r : Query} (d : SweepData r)

def source := decode d.w 0
def target := decode d.w 1

def adjacent : Bits d.w → Bits d.w → Prop :=
  imageEdge (nodeBits d.fits) (d.atlas.adjacent r.compact r.start r.goal)

theorem search :
    r.path ↔ Reach d.adjacent d.source d.target := by
  exact (d.atlas.connectivity r.compact r.start r.goal d.a d.b).trans
    (reach_image (nodeBits_injective d.fits d.atlas.nonzero d.le) _ _ _).symm

theorem answer_iff (e : Succinct.Edge) (z : Word)
    (ok : ∀ i j : Bits d.w, e z i.val j.val = true ↔ d.adjacent i j) :
    Succinct.answer e z d.source d.target = true ↔ r.path := by
  have eq : (fun i j : Bits d.w => e z i.val j.val = true) = d.adjacent :=
    funext fun i => funext fun j => propext (ok i j)
  rw [Succinct.answer_ok,eq,d.search]

end SweepData
#print axioms SweepData.answer_iff

end
end Bridge.Workspace.Param
