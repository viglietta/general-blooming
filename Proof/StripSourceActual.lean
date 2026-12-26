import StripSourceData
import StripSourceJoint
import DividerDevice

noncomputable section
namespace SaddleMount.Strip.Source
open FreeNet.Distributed FreeNet.Distributed.DividerSpine FreeNet.Distributed.Twelve
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n}

def device (Z : Scheme I) : Front.Device I :=
  ⟨Z,sourceRadius (wire I),boardWidth (wire I),room I,explicit_scale I⟩

theorem device_spec (Z : Scheme I) :
    (∀ strict : Bool, (device Z).possible strict ↔ I.canReverse) ∧
    (∀ b : Blade I, 3 ≤ (Z.board (explicit_scale I)).sides b ∧
      (Z.board (explicit_scale I)).sides b ≤ 12) := by
  refine ⟨(device Z).iff,fun b => ?_⟩
  obtain ⟨l,h⟩ := (Z.board (explicit_scale I)).sizes b
  exact ⟨l,h.trans (Z.costs b).2⟩

def shellBits (n extra : ℕ) := 40 * sourceBits n + extra

theorem left_budget (I : SingleCut.Instance n) (extra : ℕ) :
    (explicit_scale I).leftChain.T ≤ 2^(shellBits (wire I) extra) := by
  have h := power_for_radius (C:=(explicit_scale I).leftChain)
    (s:=sourceRadius (wire I)) rfl (tol_positive _) (d:=sourceBits (wire I)) le_rfl
  exact h.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ extra))

theorem right_budget (I : SingleCut.Instance n) (extra : ℕ) :
    (explicit_scale I).rightChain.T ≤ 2^(shellBits (wire I) extra) :=
  left_budget I extra

def Ready (s : ℝ) (right : Bool) {m : ℕ} {C : Chain} (A : Cuts C m) (k : ℕ) :=
  C.w = s^40 ∧ Pair.Small s ∧ C.T ≤ 2^k ∧
  ∀ j : Fin m, let i := A.mark j
    let δ := tolerance k
    mid i < C.exit i-C.w*δ ∧ C.exit i+C.w*δ < C.last ∧
      signed C s right (atOffset s right A j (-δ)) < -7*δ/10 ∧
      7*δ/10 < signed C s right (atOffset s right A j δ) ∧
      5*(j.val:ℝ)^2*(32*C.T)/(parameter k:ℝ) ≤ δ/8 ∧
      8*(2*(j.val:ℚ)+1) ≤ parameter k

theorem ready {m k : ℕ} {C : Chain} {s : ℝ} (right : Bool) (A : Cuts C m)
    (w : C.w = s^40) (H : Pair.Small s) (big : C.T ≤ 2^k) :
    Ready s right A k := by
  refine ⟨w,H,big,fun j => ?_⟩
  obtain ⟨a,b,c,d,e⟩ := offset_bounds s right A j big
  exact ⟨a,b,c,d,e,(power_budget big ((index_bound A j).trans (A.within j).le)).1⟩

theorem both_rims (Z : Scheme I) (extra : ℕ) :
    let S := explicit_scale I
    let k := shellBits (wire I) extra
    Ready (sourceRadius (wire I)) false (Z.rowCuts S) k ∧
      Ready (sourceRadius (wire I)) true (Z.colCuts S) k :=
  ⟨ready false _ rfl (explicit_scale I).left.toSmall (left_budget I extra),
    ready true _ rfl (explicit_scale I).right.toSmall (right_budget I extra)⟩

theorem source (I : SingleCut.Instance n) :
    ∃ Z : Scheme I,
      (∀ strict : Bool, (device Z).possible strict ↔ I.canReverse) ∧
      (∀ b : Blade I, 3 ≤ (Z.board (explicit_scale I)).sides b ∧
        (Z.board (explicit_scale I)).sides b ≤ 12) ∧
      ∀ extra : ℕ, let k := shellBits (wire I) extra
        Ready (sourceRadius (wire I)) false (Z.rowCuts (explicit_scale I)) k ∧
          Ready (sourceRadius (wire I)) true (Z.colCuts (explicit_scale I)) k := by
  obtain ⟨Z⟩ := scheme I
  exact ⟨Z,(device_spec Z).1,(device_spec Z).2,both_rims Z⟩

#print axioms both_rims
#print axioms source
end SaddleMount.Strip.Source
end
