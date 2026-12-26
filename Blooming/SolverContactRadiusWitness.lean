import SolverContactRadiusGroups

namespace FiniteDrawing.FiniteZero.ContactRadius.Shell.Pair
open Complexity Bridge.Workspace LeanCanny.ETR Set
open SectionTerms (locus)
open Layout (project fst snd slacks early late root objective pack)
noncomputable section

abbrev len (n k : ℕ) := width n (outer k)
abbrev Data (n m k : ℕ) := Layout.Input (len n k) m

variable {m n k : ℕ} {P : Term} {le : m ≤ n}

def eye (le : m ≤ n) (k : ℕ) (x : Packet n (outer k)) :=
  project le (base n (outer k) x)

def good (le : m ≤ n) (P : Term) (k : ℕ) (p : Data n m k) :=
  let d := len n k
  let x := fst d m p
  let y := snd d m p
  x ∈ state n (outer k) P ∧ y ∈ state n (outer k) P ∧
  penalty 0 (base n (outer k) x) + (early d m p)^2 = size k ∧
  penalty 0 (base n (outer k) y) + (late d m p)^2 = size (thrice k) ∧
  objective d m p = (size (twice k))⁻¹ ∧
  ∀ i, objective d m p =
    (eye le k x i - eye le k y i)^2 + (slacks d m p i)^2

theorem lower {p : Data n m k} (h : good le P k p) :
    let d := len n k
    fst d m p ∈ state n (outer k) P ∧ snd d m p ∈ state n (outer k) P ∧
    close le k (fst d m p) (snd d m p) := by
  let d := len n k
  obtain ⟨hx,hy,hR,hS,hv,hz⟩ := h
  refine ⟨hx,hy,(le_add_of_nonneg_right (sq_nonneg _)).trans_eq hR,
    (le_add_of_nonneg_right (sq_nonneg _)).trans_eq hS,?_⟩
  rw [← hv]
  exact (fits_iff (eye le k (fst d m p)) (eye le k (snd d m p)) (objective d m p)).mp
    ⟨slacks d m p,root d m p,rfl,hz⟩

theorem lift {x y : Packet n (outer k)} (hx : x ∈ state n (outer k) P)
    (hy : y ∈ state n (outer k) P) (h : close le k x y) :
    ∃ p : Data n m k, good le P k p ∧ fst (len n k) m p = x ∧ snd (len n k) m p = y := by
  obtain ⟨a,b,c⟩ := h
  obtain ⟨z,w,e,hit⟩ := (fits_iff (eye le k x) (eye le k y) (size (twice k))⁻¹).mpr c
  let u := Real.sqrt (size k - penalty 0 (base n (outer k) x))
  let v := Real.sqrt (size (thrice k) - penalty 0 (base n (outer k) y))
  refine ⟨pack x y z w u v,?_,Layout.fst_pack _ _ _ _ _ _,Layout.snd_pack _ _ _ _ _ _⟩
  simp only [good,Layout.fst_pack,Layout.snd_pack,Layout.early_pack,Layout.late_pack,
    Layout.slacks_pack,objective,Layout.root_pack,u,v,Real.sq_sqrt (sub_nonneg.mpr a),
    Real.sq_sqrt (sub_nonneg.mpr b)]
  refine ⟨hx,hy,by ring,by ring,e.symm,?_⟩
  rw [← e]
  exact hit

theorem edge_iff {z w : Packet n (outer k)} :
    edge le P k z w ↔ ∃ p : Data n m k, good le P k p ∧
      JoinedIn (state n (outer k) P) z (fst (len n k) m p) ∧
      JoinedIn (state n (outer k) P) w (snd (len n k) m p) := by
  constructor
  · rintro ⟨x,hx,y,hy,h⟩
    obtain ⟨p,hp,a,b⟩ := lift (P:=P) (pathComponentIn_subset hx) (pathComponentIn_subset hy) h
    exact ⟨p,hp,by rw [a]; exact hx,by rw [b]; exact hy⟩
  · rintro ⟨p,hp,hx,hy⟩
    exact ⟨_,hx,_,hy,(lower hp).2.2⟩

#print axioms edge_iff
end
end FiniteDrawing.FiniteZero.ContactRadius.Shell.Pair
