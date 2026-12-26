import SolverPolyGenerate
import SolverSignedReal

namespace FiniteDrawing.FiniteZero.Thom
open Polynomial
noncomputable section
open scoped Classical

variable {P Q p v r w S V : Poly} {t : ℕ}

def Skipped (P Q : Poly) (t : ℕ) :=
  ∃ S V, Admissible P Q t S V ∧ S ≠ 0 ∧ natDegree S < t

structure Pick (P Q : Poly) (t : ℕ) (S V : Poly) : Prop where
  ok : Admissible P Q t S V
  top : (∃ R W, Admissible P Q t R W ∧ R.coeff t ≠ 0) → S.coeff t ≠ 0

def contribution (P Q : Poly) (t : ℕ) (S V : Poly) : ℤ :=
  if Skipped P Q t then 0
  else if (natDegree P - natDegree V + t)%2 = 0 then 0
  else signed (lc P * S.coeff t * lc V)

def jump (p r : Poly) : ℤ :=
  if (natDegree p + natDegree r)%2 = 0 then 0 else signed (lc p * lc r)

theorem Frame.admit (h : Frame P Q p v r w)
    (a : natDegree r ≤ t) (b : t < natDegree p) : Admissible P Q t r w :=
  ⟨h.curr,a,.inr (by have := h.balance; omega)⟩

theorem Frame.not_skipped (h : Frame P Q p v r w) (nz : P ≠ 0) (nr : r ≠ 0) :
    ¬ Skipped P Q (natDegree r) := by
  rintro ⟨s,z,a,ne,lt⟩
  obtain ⟨c,rfl,_⟩ := h.multiple nz (h.lower.resolve_left nr) (.inr le_rfl) a
  have nc : c ≠ 0 := fun e => ne (by rw [e,zero_mul])
  rw [degree_product nc nr] at lt
  omega

theorem Frame.equal_sign (h : Frame P Q p v r w) (c : ℝ) (hc : c ≠ 0) :
    signed (lc P * (c * lc r) * (c * lc w)) = signed (lc p * lc r) := by
  have orient := signed_pos h.orientation
  simp only [signed_mul] at orient ⊢
  calc
    _ = signed (lc P) * signed (lc p) * signed (lc w) *
        (signed (lc p) * signed (lc r)) * (signed c * signed c) := by
      have e := signed_square (lc_ne h.nz)
      rw [show signed (lc P) * signed (lc p) * signed (lc w) * (signed (lc p) * signed (lc r)) =
          signed (lc P) * signed (lc r) * signed (lc w) * (signed (lc p) * signed (lc p))
          by ring,e]
      ring
    _ = _ := by rw [orient,signed_square hc,one_mul,mul_one]

theorem Frame.read (h : Frame P Q p v r w) (nz : P ≠ 0) (nr : r ≠ 0)
    (a : Pick P Q (natDegree r) S V) :
    contribution P Q (natDegree r) S V = jump p r := by
  have low := h.lower.resolve_left nr
  have ne := a.top ⟨r,w,h.admit le_rfl low,lc_ne nr⟩
  obtain ⟨c,rfl,rfl⟩ := h.multiple nz low (.inr le_rfl) a.ok
  have nc : c ≠ 0 := by rintro rfl; simp at ne
  have dc : natDegree c = 0 := by
    have := a.ok.2.1
    rw [degree_product nc nr] at this
    omega
  have eq := top_product nc nr
  rw [dc,zero_add] at eq
  rw [contribution,ite_eq_right (h.not_skipped nz nr),jump,degree_product nc h.top,
    dc,zero_add,show natDegree P - natDegree w = natDegree p by have := h.balance; omega,
    eq,leading_product nc h.top,h.equal_sign _ (lc_ne nc)]

#print axioms Frame.read
end
end FiniteDrawing.FiniteZero.Thom
