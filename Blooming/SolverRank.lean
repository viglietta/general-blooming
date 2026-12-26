import SolverGradient
import SolverEnumeration

namespace FiniteDrawing.FiniteZero.Reciprocal
open Signs LeanCanny.ETR Set
open Bridge.SourceSpace (Bits)

variable (n : ℕ) (f : Formula)

def before (x y : Index n f → ℝ) :=
  ∃ k < n + (tests f).length,
    (∀ j < k, env n f (unpack n f x) j = env n f (unpack n f y) j) ∧
      env n f (unpack n f x) k < env n f (unpack n f y) k

variable {x y z : Index n f → ℝ}

theorem before_irrefl (x : Index n f → ℝ) : ¬ before n f x x := by
  rintro ⟨k,_,_,h⟩
  exact lt_irrefl _ h

theorem before_trans (a : before n f x y) (b : before n f y z) :
    before n f x z := by
  obtain ⟨i,hi,u,v⟩ := a
  obtain ⟨j,hj,w,t⟩ := b
  rcases lt_trichotomy i j with h|rfl|h
  · exact ⟨i,hi,fun k hk => (u k hk).trans (w k (hk.trans h)),v.trans_eq (w i h)⟩
  · exact ⟨i,hi,fun k hk => (u k hk).trans (w k hk),v.trans t⟩
  · exact ⟨j,hj,fun k hk => (u k (hk.trans h)).trans (w k hk),(u j h).trans_lt t⟩

theorem before_total (ne : x ≠ y) : before n f x y ∨ before n f y x := by
  classical
  let a := env n f (unpack n f x)
  let b := env n f (unpack n f y)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  have ex : ∃ j, a j ≠ b j := ⟨slot n f i,by simpa [a,b,env_slot]⟩
  let k := Nat.find ex
  have bound : k < n + (tests f).length := by
    by_contra! h
    exact Nat.find_spec ex ((env_unused n f _ h).trans (env_unused n f _ h).symm)
  have same : ∀ j < k, a j = b j := fun j hj => not_not.mp (Nat.find_min ex hj)
  rcases lt_or_gt_of_ne (show a k ≠ b k from Nat.find_spec ex) with h|h
  · exact .inl ⟨k,bound,same,h⟩
  · exact .inr ⟨k,bound,fun j hj => (same j hj).symm,h⟩

noncomputable def rank (z : Index n f → ℝ) :=
  {y ∈ sampleSet n f | before n f y z}.ncard

theorem rank_lt (hx : x ∈ sampleSet n f) : rank n f x < (sampleSet n f).ncard := by
  apply Set.ncard_lt_ncard _ (sample_spec n f).1
  exact ⟨fun _ h => h.1,fun sub => before_irrefl n f x (sub hx).2⟩

theorem rank_strict (hx : x ∈ sampleSet n f) (h : before n f x y) :
    rank n f x < rank n f y := by
  have fin : {a ∈ sampleSet n f | before n f a y}.Finite :=
    (sample_spec n f).1.subset (fun _ a => a.1)
  apply Set.ncard_lt_ncard _ fin
  exact ⟨fun _ a => ⟨a.1,before_trans n f a.2 h⟩,
    fun sub => before_irrefl n f x (sub (show x ∈ _ from ⟨hx,h⟩)).2⟩

theorem rank_inj : Set.InjOn (rank n f) (sampleSet n f) := by
  intro x hx y hy e
  by_contra ne
  rcases before_total n f ne with h|h
  · exact (rank_strict n f hx h).ne e
  · exact (rank_strict n f hy h).ne e.symm

theorem rank_full {i : ℕ} (h : i < (sampleSet n f).ncard) :
    ∃ z ∈ sampleSet n f, rank n f z = i := by
  let := (sample_spec n f).1.fintype
  let r : (sampleSet n f) → Fin (sampleSet n f).ncard := fun z =>
    ⟨rank n f z.val,rank_lt n f z.property⟩
  have b : Function.Bijective r := by
    apply (Fintype.bijective_iff_injective_and_card r).mpr
    refine ⟨fun x y e => Subtype.ext (rank_inj n f x.property y.property (congrArg Fin.val e)),?_⟩
    rw [Fintype.card_fin,Set.fintypeCard_eq_ncard]
  obtain ⟨z,hz⟩ := b.2 ⟨i,h⟩
  exact ⟨z.val,z.property,congrArg Fin.val hz⟩

noncomputable def address (w : ℕ) (z : Index n f → ℝ) : Bits w :=
  wordEquiv w (if h : rank n f z < 2^w then ⟨rank n f z,h⟩ else ⟨0,Nat.two_pow_pos w⟩)

variable (w : ℕ) (h : (sampleSet n f).ncard ≤ 2^w)
include h

theorem address_value (hx : x ∈ sampleSet n f) :
    ((wordEquiv w).symm (address n f w x)).val = rank n f x := by
  rw [address,Equiv.symm_apply_apply,dite_eq_left ((rank_lt n f hx).trans_le h)]

theorem address_inj : Set.InjOn (address n f w) (sampleSet n f) := by
  intro x hx y hy e
  apply rank_inj n f hx hy
  rw [← address_value n f w h hx,← address_value n f w h hy,e]

theorem address_used (b : Bits w) :
    (∃ x ∈ sampleSet n f, address n f w x = b) ↔
      ((wordEquiv w).symm b).val < (sampleSet n f).ncard := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [address_value n f w h hx]
    exact rank_lt n f hx
  · intro hi
    obtain ⟨x,hx,e⟩ := rank_full n f hi
    refine ⟨x,hx,(wordEquiv w).symm.injective (Fin.ext ?_)⟩
    exact (address_value n f w h hx).trans e

#print axioms address_used
#print axioms rank_lt
#print axioms rank_inj
#print axioms address_inj
end FiniteDrawing.FiniteZero.Reciprocal
