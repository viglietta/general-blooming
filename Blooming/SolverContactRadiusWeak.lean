import SolverContactRadiusRounded

namespace FiniteDrawing.FiniteZero.ContactRadius.Shell
open Complexity Bridge.Workspace LeanCanny.ETR Set
open SectionTerms (locus)
open Layout (project project_cont)
noncomputable section

variable {m n k : ℕ} {P : Term} {le : m ≤ n} {x y : Fin n → ℝ}

theorem Rounded.no_tie (h : Rounded le P k)
    (hx : x ∈ locus n P) (hy : y ∈ locus n P) :
    bounded (part n P x) (part n P y) (penalty 0) (penalty 0) (project le) (project le)
      (size k) (size (thrice k)) ≠ (size (twice k))⁻¹ := by
  obtain ⟨M,d,ok,law⟩ := h.room
  unfold Layout.familySet at law
  rw [radial_eq] at law
  have hi : size k ≤ size (thrice k) := size_le (by unfold thrice; omega)
  have ca := project_cont le
  obtain ⟨q,nz,height,eq⟩ := law
  obtain ⟨i,j,cuts⟩ := ok.cuts nz height
  obtain ⟨p,hp,v,low⟩ := local_cost (h.seed.tail hx) (h.seed.tail hy) ca ca le_rfl hi
    (part_open n P x) (part_open n P y) (Layout.fst_cont n m) (Layout.snd_cont n m)
    (Layout.presents le (locus n P) (locus n P) (penalty 0) (penalty 0) _ _)
  intro e
  apply cuts.cross _ le_rfl
  rw [← e,← v]
  exact eq _ _ p hp low

def weak (le : m ≤ n) (P : Term) (k : ℕ) (x y : Fin n → ℝ) :=
  ∃ z ∈ cut (part n P x) (penalty 0) (size k),
    ∃ w ∈ cut (part n P y) (penalty 0) (size (thrice k)),
      score (project le) (project le) (z,w) ≤ (size (twice k))⁻¹

theorem Rounded.weak_iff (h : Rounded le P k)
    (hx : x ∈ locus n P) (hy : y ∈ locus n P) :
    (∃ z ∈ project le '' part n P x, z ∈ closure (project le '' part n P y)) ↔
      weak le P k x y := by
  have hi : size k ≤ size (thrice k) := size_le (by unfold thrice; omega)
  refine (h.plan.contact x hx y hy).trans ?_
  constructor
  · rintro ⟨z,hz,w,hw,d⟩
    exact ⟨z,hz,w,hw,d.le⟩
  · rintro ⟨z,hz,w,⟨hw,hw'⟩,d⟩
    have H := h.seed.tail hx
    have J := h.seed.tail hy
    have ca := project_cont le
    have T := J.product (H.compact _ le_rfl) (H.nonempty le_rfl)
    have b := T.le_cost_at (score_continuous ca ca) hi (x:=(z,w)) ⟨⟨hz,hw⟩,hw'⟩
    exact (bounded_lt_iff H J ca ca le_rfl hi _).mp (lt_of_le_of_ne (b.trans d)
      (h.no_tie hx hy))

#print axioms Rounded.weak_iff
end
end FiniteDrawing.FiniteZero.ContactRadius.Shell
