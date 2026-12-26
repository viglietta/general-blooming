import SolverShellShiftOrdinal

noncomputable section
namespace SaddlePolygon.Boundary.Outline
open scoped Classical
set_option maxHeartbeats 350000
variable {K : Set Point} {P : Outline K} {i : P.Vertex} {A : Type}

structure Catalog (P : Outline K) (i : P.Vertex) (A : Type) where
  good : A → Prop
  xy : A → Point
  earlier : A → A → Prop
  valid : ∀ a, good a → xy a ∈ P.verts
  cover : ∀ v : P.Vertex, ∃ a, good a ∧ xy a = v.val
  unique : ∀ a b, good a → good b → xy a = xy b → a = b
  ordered : ∀ a b (ha : good a) (hb : good b),
    earlier a b ↔ P.ordinal i ⟨xy a, valid a ha⟩ < P.ordinal i ⟨xy b, valid b hb⟩

namespace Catalog
variable (C : P.Catalog i A) [Fintype A]

def indexOf (a : A) := ∑ b, if C.good b ∧ C.earlier b a then 1 else 0

private theorem count {p : A → Prop} [DecidablePred p] {k : ℕ} (u : k ≤ P.n i + 1)
    (part : ∀ a, p a → C.good a)
    (dec : ∀ a (h : C.good a), p a ↔ P.ordinal i ⟨C.xy a,C.valid a h⟩ < k) :
    (∑ a, if p a then 1 else 0) = k := by
  have e : (Finset.univ.filter p).card = (Finset.range k).card := by
    let h := fun (a : A) (m : a ∈ Finset.univ.filter p) => part a (Finset.mem_filter.mp m).2
    let v := fun a m => (⟨C.xy a,C.valid a (h a m)⟩ : P.Vertex)
    refine Finset.card_bij (fun a m => P.ordinal i (v a m)) ?_ ?_ ?_
    · intro a ha
      exact Finset.mem_range.mpr ((dec a (h a ha)).mp (Finset.mem_filter.mp ha).2)
    · intro a ha b hb t
      exact C.unique a b (h a ha) (h b hb)
        (congrArg Subtype.val (P.ordinal_inj i t))
    · intro j hj
      have t := Finset.mem_range.mp hj
      let r : P.Index i := ⟨j,lt_of_lt_of_le t u⟩
      obtain ⟨a,ha,d⟩ := C.cover (P.labels i r)
      have z : P.ordinal i ⟨C.xy a,C.valid a ha⟩ = j := by
        rw [show (⟨C.xy a,C.valid a ha⟩ : P.Vertex) = P.labels i r from Subtype.ext d]
        exact P.ordinal_at i r
      exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(dec a ha).mpr (z.symm ▸ t)⟩,z⟩
  rw [Finset.card_range] at e
  rw [← Finset.sum_filter]
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] using e

theorem size : (∑ a, if C.good a then 1 else 0) = P.n i + 1 :=
  C.count le_rfl (fun _ => id) (fun _ h => iff_of_true h (Fin.isLt _))

theorem index_eq {a : A} (ha : C.good a) :
    C.indexOf a = P.ordinal i ⟨C.xy a,C.valid a ha⟩ := by
  unfold indexOf
  refine C.count (p:=fun b => C.good b ∧ C.earlier b a)
    (k:=P.ordinal i ⟨C.xy a,C.valid a ha⟩) (((P.labels i).symm ⟨C.xy a,C.valid a ha⟩).isLt).le
    (fun _ h => h.1) ?_
  exact fun b hb => (and_iff_right hb).trans (C.ordered b a hb ha)

theorem read (j : P.Index i) (f : Point → ℝ) :
    (∑ a, if C.good a ∧ C.indexOf a = j.val then f (C.xy a) else 0) =
    f (P.labels i j).val := by
  obtain ⟨a,ha,e⟩ := C.cover (P.labels i j)
  have idx : C.indexOf a = j.val := by
    rw [C.index_eq ha,show (⟨C.xy a,C.valid a ha⟩ : P.Vertex) = P.labels i j from Subtype.ext e,
      P.ordinal_at]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · rw [ite_eq_left ⟨ha,idx⟩,e]
  intro b _ ne
  refine ite_eq_right fun h => ne (C.unique b a h.1 ha ?_)
  exact congrArg Subtype.val (P.ordinal_inj i ((C.index_eq h.1).symm.trans
    (h.2.trans (idx.symm.trans (C.index_eq ha)))))

#print axioms size
#print axioms read
end Catalog
end SaddlePolygon.Boundary.Outline
