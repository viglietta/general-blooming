import SourceTableTrace

namespace FreeNet.Source.Table
open Complexity ConvexUnfolding Bridge Bridge.SourceSpace
open Wire

theorem covers (w y : Word) (h : y.length < room w.length) :
    ∃ i < 2^(room w.length), candidate w i = y := by
  let z := NCLWord.unary (room w.length-y.length-1) ++ y
  have hz : z.length = room w.length := by
    simp [z,NCLWord.unary]
    omega
  obtain ⟨i,hi,e⟩ := SourceSpace.covers _ ⟨z,hz⟩
  have a : Controller.field (room w.length) i = z := congrArg Subtype.val e
  exact ⟨i,hi,by rw [candidate,a]; exact Emit.after_unary _ _⟩

theorem result_iff (w : Word) (k : Nat) :
    result w k = true ↔ ∃ i < k, qualifies w (candidate w i) = true ∧
      graph (candidate w i) = true := by
  induction k with
  | zero => simp [result]
  | succ k ih =>
    rw [result,Bool.or_eq_true,Bool.and_eq_true,ih]
    constructor
    · rintro (h|⟨i,hi,a⟩)
      · exact ⟨k,Nat.lt_succ_self k,h⟩
      · exact ⟨i,by omega,a⟩
    · rintro ⟨i,hi,a⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|lt
      · exact .inl (e ▸ a)
      · exact .inr ⟨i,lt,a⟩

theorem accepts_iff (w : Word) (P : NCLWord.Input → Prop) (ok : ∀ i, P i ↔ i.2.canReverse) :
    acceptsTable w = true ↔ recorded P w := by
  rw [acceptsTable,result_iff]
  constructor
  · rintro ⟨i,_,h,hg⟩
    rw [qualifies,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨n,I,he⟩ := (clean_exact _).mp h.1
    have hw := h.2
    rw [he,writer_spec] at hw
    rw [he,graph_encode] at hg
    exact ⟨⟨_,I⟩,hw,(ok ⟨_,I⟩).mpr hg⟩
  · rintro ⟨⟨n,I⟩,rfl,h⟩
    obtain ⟨i,hi,e⟩ := covers _ _ (source_bound I)
    refine ⟨i,hi,?_⟩
    rw [e,qualifies,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨clean_encode I,writer_spec I⟩,(graph_encode I).mpr ((ok ⟨_,I⟩).mp h)⟩

theorem membership (P : NCLWord.Input → Prop) (ok : ∀ i, P i ↔ i.2.canReverse) :
    TapeSpace.InPSPACE (recorded P) := by
  have eq : recorded P = fun w => acceptsTable w = true :=
    funext (fun w => propext (accepts_iff w P ok).symm)
  rw [eq]
  exact Cycle.space setup_poly step_poly bound_poly history

theorem complete (P : NCLWord.Input → Prop) (ok : ∀ i, P i ↔ i.2.canReverse) :
    TapeSpace.InPSPACE (recorded P) ∧
      ∀ A, TapeSpace.InPSPACE A → PolyRed A (recorded P) :=
  ⟨membership P ok,recorded_hard P ok⟩

def canonical (w : Word) := ∃ i : NCLWord.Input, wiring i.2 = w

theorem recorded_spec (P : NCLWord.Input → Prop) (ok : ∀ i, P i ↔ i.2.canReverse) :
    recorded P = fun w => canonical w ∧ tableReach w := by
  funext w
  apply propext
  constructor
  · rintro ⟨i,rfl,h⟩
    exact ⟨⟨i,rfl⟩,(table_iff _).mpr ((ok i).mp h)⟩
  · rintro ⟨⟨i,rfl⟩,h⟩
    exact ⟨i,rfl,(ok i).mpr ((table_iff _).mp h)⟩

theorem canonical_complete :
    TapeSpace.InPSPACE (fun w => canonical w ∧ tableReach w) ∧
      ∀ A, TapeSpace.InPSPACE A → PolyRed A (fun w => canonical w ∧ tableReach w) := by
  let P := fun i : NCLWord.Input => i.2.canReverse
  rw [← recorded_spec P (fun _ => Iff.rfl)]
  exact complete P (fun _ => Iff.rfl)

end FreeNet.Source.Table

#print axioms FreeNet.Source.Table.complete
#print axioms FreeNet.Source.Table.canonical_complete
