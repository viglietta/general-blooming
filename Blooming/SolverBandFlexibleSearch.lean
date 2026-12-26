import SolverBandFlexible
import SolverBandMachine
import SolverBandChoiceDefs

namespace Bridge.Workspace.Param.Flexible
open FiniteDrawing.FiniteZero Thom Sweep LeanCanny.ETR Set
open SectionTerms (locus onVector)
open SingleCut SourceSpace Complexity
noncomputable section

variable {r : Query} (d : SweepData r)
  (v : Span d.q → ℝ) (hv : ∀ b, v b ∈ Ioo b.val.lo b.val.hi)

abbrev Vertices (d : SweepData r) (v : Span d.q → ℝ) := Nodes r.P r.h d.M d.N d.g v

def encode (i : Vertices d v) : Bits d.w :=
  nodeBits d.fits (shift v hv d.atlas r.compact i)

theorem encode_injective : Function.Injective (encode d v hv) :=
  (nodeBits_injective d.fits d.atlas.nonzero d.le).comp (shift v hv d.atlas r.compact).injective

theorem encode_fields (b : Span d.q) (j : usedTags r.P r.h d.M d.N d.g (v b)) :
    let z := Controller.value (encode d v hv (.inr ⟨b,j⟩)).val
    lowField r.n d.N d.D z = (cutIndex d.D d.q ⟨b.val.lo,b.val.lo_root⟩).val ∧
    highField r.n d.N d.D z = (cutIndex d.D d.q ⟨b.val.hi,b.val.hi_root⟩).val ∧
    tagField r.n d.N z = j.val.val := by
  let k : usedTags r.P r.h d.M d.N d.g (mid b) :=
    ⟨j.val,(d.atlas.usedTags_eq r.compact b (hv b)) ▸ j.property⟩
  let z := (nodeCode d.D (.inr ⟨b,k⟩ : Param.Nodes r.P r.h d.M d.N d.g d.q))
  have eq : Controller.value (encode d v hv (.inr ⟨b,j⟩)).val = z.val :=
    Controller.value_field d.w z.val (z.isLt.trans_le d.fits)
  dsimp only
  rw [eq]
  exact nodeCode_fields d.D b k

def bitsAdjacent : Bits d.w → Bits d.w → Prop :=
  imageEdge (encode d v hv) (adjacent v hv d.atlas r.compact r.start r.goal)

theorem unchanged : bitsAdjacent d v hv = d.adjacent := by
  let e := shift v hv d.atlas r.compact
  funext i j
  apply propext
  constructor
  · rintro ⟨a,b,l,r',hit⟩
    refine ⟨e a,e b,l,r',?_⟩
    unfold adjacent at hit
    rw [node_eq,node_eq] at hit
    exact hit
  · rintro ⟨a,b,l,r',hit⟩
    obtain ⟨a,rfl⟩ := e.surjective a
    obtain ⟨b,rfl⟩ := e.surjective b
    exact ⟨a,b,l,r',by unfold adjacent; rw [node_eq,node_eq]; exact hit⟩

theorem search : r.path ↔ Reach (bitsAdjacent d v hv) d.source d.target := by
  rw [unchanged]
  exact d.search

def algebraicAdjacent : Bits d.w → Bits d.w → Prop :=
  bitsAdjacent d BandChoice.point BandChoice.point_mem

theorem algebraic_search : r.path ↔ Reach (algebraicAdjacent d) d.source d.target :=
  search d BandChoice.point BandChoice.point_mem

end
#print axioms encode_fields
#print axioms unchanged
#print axioms algebraic_search
end Bridge.Workspace.Param.Flexible
