import SolverGradient
import SolverAnchors
import SolverDiagram
import SolverRank

namespace FiniteDrawing.Signs
open LeanCanny.ETR Set
open Bridge.SourceSpace (Bits)
open FiniteZero.Reciprocal (Index unpack unpack_cont limit sampleSet sample_spec)

variable {n w : ℕ} {f : Formula}

theorem sample_budget (n : ℕ) (f : Formula) :
    (sampleSet n f).ncard ≤ 2^budget n f := by
  apply (sample_spec n f).2.1.trans
  apply le_trans _ (component_bit_bound _ _)
  exact (Nat.pow_le_pow_left (show 2*limit f+1 ≤ 2*(2*limit f+4)+1 by omega) _).trans
    (Nat.pow_le_pow_right (by omega) (by omega))

def byAddress (n : ℕ) (f : Formula) (w : ℕ) (e : (Index n f → ℝ) → Bits w)
    (i : Bits w) : Set (Fin n → ℝ) :=
  {y | ∃ z ∈ sampleSet n f, e z = i ∧ (unpack n f z).1 ∈ accepted n f ∧
    y ∈ shadow n f (unpack n f z).1}

theorem byAddress_pieces (hf : f.arity ≤ n) {e : (Index n f → ℝ) → Bits w}
    (inj : Set.InjOn e (sampleSet n f)) :
    Pieces n f (byAddress n f w e) (fun i j => incident (byAddress n f w e i) (byAddress n f w e j)) := by
  obtain ⟨_,_,_,cov⟩ := sample_spec n f
  have image := FiniteZero.Reciprocal.image n f
  refine ⟨?_,?_,fun _ _ => Iff.rfl⟩
  · intro y hy
    have mem := lift_mem hf y
    rw [← image] at mem
    obtain ⟨v,hv,ev⟩ := mem
    obtain ⟨z,hz,path⟩ := cov v hv
    have p := path.map (unpack_cont n f).continuousOn
    rw [image,ev] at p
    have ok : (unpack n f z).1 ∈ accepted n f := (truth hf p).mpr hy
    refine ⟨e z,z,hz,rfl,ok,lift n f y,?_,rfl⟩
    change JoinedIn (surface n f) (lift n f (unpack n f z).1) (lift n f y)
    rw [unique hf p.source_mem]
    exact p
  · rintro i ⟨_,z,hz,eq,ok,_⟩
    refine ⟨(unpack n f z).1,ok,Subset.antisymm ?_ ?_⟩
    · rintro y ⟨u,hu,b,_,p⟩
      rwa [inj hu hz (b.trans eq.symm)] at p
    · exact fun _ h => ⟨z,hz,eq,ok,h⟩

open FiniteZero.Reciprocal (address address_inj address_value rank)

def indexed (n : ℕ) (f : Formula) (w : ℕ) (i : Bits w) : Set (Fin n → ℝ) :=
  {y | ∃ z ∈ sampleSet n f, address n f w z = i ∧ (unpack n f z).1 ∈ accepted n f ∧
    y ∈ shadow n f (unpack n f z).1}

theorem sample_capacity (hw : budget n f ≤ w) : (sampleSet n f).ncard ≤ 2^w :=
  (sample_budget n f).trans (Nat.pow_le_pow_right (by decide) hw)

theorem indexed_pieces (hf : f.arity ≤ n) (hw : budget n f ≤ w) :
    Pieces n f (indexed n f w) (fun i j => incident (indexed n f w i) (indexed n f w j)) :=
  byAddress_pieces hf (address_inj n f w (sample_capacity hw))

theorem indexed_iff (hw : budget n f ≤ w) (i : Bits w) (y : Fin n → ℝ) :
    y ∈ indexed n f w i ↔ ∃ z ∈ sampleSet n f, rank n f z = ((wordEquiv w).symm i).val ∧
      y ∈ anchor n f (unpack n f z).1 := by
  constructor
  · rintro ⟨z,hz,rfl,e⟩
    exact ⟨z,hz,(address_value n f w (sample_capacity hw) hz).symm,e⟩
  · rintro ⟨z,hz,eq,e⟩
    refine ⟨z,hz,(wordEquiv w).symm.injective (Fin.ext ?_),e⟩
    exact (address_value n f w (sample_capacity hw) hz).trans eq

theorem indexed_at (hw : budget n f ≤ w) {z} (hz : z ∈ sampleSet n f) :
    indexed n f w (address n f w z) = anchor n f (unpack n f z).1 := by
  ext y
  constructor
  · rintro ⟨u,hu,b,p⟩
    have eq := address_inj n f w (sample_capacity hw) hu hz b
    subst u
    exact p
  · intro hy
    exact ⟨z,hz,rfl,hy⟩

theorem indexed_unused (hw : budget n f ≤ w) (i : Bits w)
    (hi : (sampleSet n f).ncard ≤ ((wordEquiv w).symm i).val) :
    indexed n f w i = ∅ := by
  apply Set.not_nonempty_iff_eq_empty.mp
  rintro ⟨y,hy⟩
  obtain ⟨z,hz,e,_⟩ := (indexed_iff hw i y).mp hy
  exact (FiniteZero.Reciprocal.rank_lt n f hz).not_ge (e.symm ▸ hi)

theorem indexed_marked (hf : f.arity ≤ n) (hw : budget n f ≤ w) (a b : Fin n → ℝ) :
    let V := marked (indexed n f w) f a b
    Pieces n f V (fun i j => incident (V i) (V j)) := by
  have h := indexed_pieces hf hw
  refine ⟨?_,?_,fun _ _ => Iff.rfl⟩
  · intro y hy
    obtain ⟨i,hi⟩ := h.total y hy
    exact ⟨ordinary i,hi⟩
  · intro i
    dsimp only [marked]
    split
    · split
      · exact anchor_sample b
      · exact anchor_sample a
    exact h.sample (payload i)

#print axioms indexed_pieces
#print axioms indexed_iff
#print axioms indexed_marked

#print axioms sample_budget
#print axioms byAddress_pieces
end FiniteDrawing.Signs
