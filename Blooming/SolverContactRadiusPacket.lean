import SolverContactRadiusChain

namespace FiniteDrawing.FiniteZero.ContactRadius.Shell
open Complexity Bridge.Workspace LeanCanny.ETR Set
open SectionTerms (locus onVector applyAt slotTerm)
open BoxSyntax (square minus square_eval minus_eval square_space minus_space)
open Boundary.Syntax (total total_eval)
open Bridge.Emit (ones)
noncomputable section

def width (n k : ℕ) := n+1+k+1
abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Packet (n k : ℕ) := Vec (width n k)

def code (n k : ℕ) (P : Term) :=
  (chain (n+1) k).add ((square (extra n P)).add
    (square (minus (radial (n+1)) (.var (n+1+k)))))

variable {n k : ℕ} {P : Term}

def view (n k : ℕ) (z : Packet n k) (i : Fin (n+1)) :=
  z ⟨i.val,by unfold width; omega⟩

def encode (n k : ℕ) (x : Vec (n+1)) (i : Fin (width n k)) :=
  if h : i.val < n+1 then x ⟨i.val,h⟩ else size (i.val-(n+1))

theorem view_encode (x : Vec (n+1)) : view n k (encode n k x) = x := by
  ext i
  rw [view,encode,dite_eq_left i.isLt]

theorem view_cont (n k : ℕ) : Continuous (view n k) :=
  continuous_pi fun _ => continuous_apply _

theorem encode_cont (n k : ℕ) : Continuous (encode n k) := by
  apply continuous_pi
  intro i
  by_cases h : i.val < n+1
  · simp only [encode,dite_eq_left h]
    exact continuous_apply _
  · simp only [encode,dite_eq_right h]
    exact continuous_const

theorem extra_packet (P : Term) (z : Packet n k) :
    (extra n P).eval (Formula.extend z) = onVector (n+1) (extra n P) (view n k z) := by
  rw [extra,applyAt,replaceVars_eval,onVector,replaceVars_eval]
  congr 1
  funext i
  by_cases lt : i < n
  · have h : i+1 < n+1 := Nat.succ_lt_succ lt
    have e : i+1 < width n k := by unfold width; omega
    simp [slotTerm,lt,Term.eval,Formula.extend,Boundary.Syntax.slot,add_comm 1 i,h,e,view]
  · simp [slotTerm,lt,Term.eval]

theorem radial_packet (z : Packet n k) :
    (radial (n+1)).eval (Formula.extend z) = penalty 0 (view n k z) := by
  rw [← radial_eq,onVector,radial,total_eval,total_eval]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := Finset.mem_range.mp hi
  have e : i < width n k := by unfold width; omega
  simp [square_eval,Term.eval,Formula.extend,h,e,view]

theorem code_zero (z : Packet n k) :
    z ∈ locus (width n k) (code n k P) ↔
      (∀ i ≤ k, Formula.extend z (n+1+i) = size i) ∧
      view n k z ∈ level n P (size k) := by
  change (code n k P).eval (Formula.extend z) = 0 ↔ _
  rw [code,Term.eval,Term.eval,square_eval,square_eval,minus_eval,Term.eval,
    extra_packet,radial_packet,add_eq_zero_iff_of_nonneg (chain_nonneg _ _ _)
      (add_nonneg (sq_nonneg _) (sq_nonneg _)),chain_zero,
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
    sq_eq_zero_iff,sq_eq_zero_iff,sub_eq_zero]
  constructor
  · rintro ⟨h,g,e⟩
    exact ⟨h,g,e.trans (h k le_rfl)⟩
  · rintro ⟨h,g,e⟩
    exact ⟨h,g,e.trans (h k le_rfl).symm⟩

theorem encode_mem {x : Vec (n+1)} (h : x ∈ level n P (size k)) :
    encode n k x ∈ locus (width n k) (code n k P) := by
  apply (code_zero _).mpr
  refine ⟨fun i hi => ?_,by rwa [view_encode]⟩
  have lt : n+1+i < width n k := by unfold width; omega
  simp [Formula.extend,lt,encode,show ¬n+1+i < n+1 by omega]

theorem encode_view {z : Packet n k} (h : z ∈ locus (width n k) (code n k P)) :
    encode n k (view n k z) = z := by
  ext i
  by_cases e : i.val < n+1
  · simp [encode,e,view]
  · have le : i.val-(n+1) ≤ k := by
      have := i.isLt
      unfold width at this
      omega
    have p := ((code_zero _).mp h).1 _ le
    rw [Nat.add_sub_of_le (le_of_not_gt e)] at p
    simpa [Formula.extend,encode,e] using p.symm

theorem code_image :
    locus (width n k) (code n k P) = encode n k '' level n P (size k) := by
  ext z
  exact ⟨fun h => ⟨_,((code_zero _).mp h).2,encode_view h⟩,
    by rintro ⟨x,h,rfl⟩; exact encode_mem h⟩

theorem compact_level (n : ℕ) (P : Term) (b : ℝ) : IsCompact (level n P b) := by
  have c : IsCompact (cut (locus (n+1) (extra n P)) (penalty 0) b) :=
    (penalty_compact 0 b).inter_left
      (isClosed_eq (SectionTerms.degree _ _).continuous continuous_const)
  unfold level
  rw [← cap_fiber (u:=b) le_rfl]
  exact Sweep.compact_fiber c (penalty_cont 0).continuousOn b

theorem compact_code (n k : ℕ) (P : Term) :
    IsCompact (locus (width n k) (code n k P)) := by
  rw [code_image]
  exact (compact_level _ _ _).image (encode_cont _ _)

variable {X : Type} {s : X → Word} {n k : X → ℕ} {P : X → Term}

theorem width_space (hn : Space s (fun x => ones (n x))) (hk : Space s (fun x => ones (k x))) :
    Space s (fun x => ones (width (n x) (k x))) :=
  (hn.unarySucc.unaryAdd hk).unarySucc

theorem code_space (hn : Space s (fun x => ones (n x))) (hk : Space s (fun x => ones (k x)))
    (hp : Space s (fun x => (P x).toData.toBits)) :
    Space s (fun x => (code (n x) (k x) (P x)).toData.toBits) :=
  (chain_space hn.unarySucc hk).addTerm ((square_space (extra_space hn hp)).addTerm
    (square_space (minus_space (radial_space hn.unarySucc) (hn.unarySucc.unaryAdd hk).variableTerm)))

#print axioms compact_code
#print axioms code_space
end
end FiniteDrawing.FiniteZero.ContactRadius.Shell
