import SolverFinite
import SolverEnumeration
import SolverBitBound
import SolverFrontier

namespace FiniteDrawing.Signs
open LeanCanny.ETR Set FiniteZero Bridge.SourceSpace
open FiniteZero.Reciprocal (Index unpack unpack_cont image degree limit)

def budget (n : ℕ) (f : Formula) := width (n + (tests f).length) (limit f)

theorem samples (n : ℕ) (f : Formula) :
    ∃ T : Set (Lifted n f), T.Finite ∧ T.ncard ≤ 2^budget n f ∧ T ⊆ surface n f ∧
      ∀ a ∈ surface n f, ∃ x ∈ T, JoinedIn (surface n f) x a := by
  obtain ⟨t,fin,bd,sub,cov⟩ := polynomial_bound (degree n f)
  rw [← Reciprocal.image n f]
  refine ⟨unpack n f '' t,fin.image _,?_,image_mono sub,?_⟩
  · apply (ncard_image_le (f := unpack n f) (s := t) (hs := fin)).trans
    simp only [Index,Fintype.card_sum,Fintype.card_fin] at bd
    exact bd.trans (component_bit_bound _ _)
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨x,hx,p⟩ := cov z hz
    exact ⟨_,mem_image_of_mem _ hx,p.map (unpack_cont n f).continuousOn⟩

theorem diagram {n : ℕ} {f : Formula} (hf : f.arity ≤ n) (w : ℕ) (hw : budget n f ≤ w) :
    ∃ U : Bits w → Set (Fin n → ℝ), Pieces n f U (fun i j => incident (U i) (U j)) ∧
      ∀ x y, JoinedIn (accepted n f) x y ↔
        ∃ i j, x ∈ U i ∧ y ∈ U j ∧ SingleCut.Reach (fun a b => incident (U a) (U b)) i j := by
  obtain ⟨T,fin,bd,sub,cov⟩ := samples n f
  obtain ⟨U,h⟩ := enumeration hf fin sub cov w (bd.trans (Nat.pow_le_pow_right (by decide) hw))
  let : Finite (Bits w) := Finite.of_equiv _ (wordEquiv w)
  exact ⟨U,h,h.path_iff hf (local_finite n f)⟩

#print axioms samples
#print axioms diagram
end FiniteDrawing.Signs
