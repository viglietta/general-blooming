import SolverContactRadiusMachine
import SolverContactRadiusFloor

namespace FiniteDrawing.FiniteZero.ContactRadius
open Complexity Bridge.Workspace LeanCanny.ETR Set
open SectionTerms (locus)
open Layout (Vec project project_cont)
open Bridge.Emit (ones)
noncomputable section

def Test {m n : ℕ} (le : m ≤ n) (P Q : Term) (R S L : ℕ) :=
  ∀ x ∈ locus n P, ∀ y ∈ locus n Q,
    (∃ z ∈ project le '' part n P x, z ∈ closure (project le '' part n Q y)) ↔
      ClosePair (part n P x) (part n Q y) (penalty 0) (penalty 0)
        (project le) (project le) (2^R) (2^S) ((2^L : ℝ)⁻¹)

theorem test {m n M h : ℕ} {P Q : Term} (le : m ≤ n)
    (law : Law (Layout.familySet le P Q (radial n) (radial n))
      (Layout.objective n m) M h)
    (a : NoMin n P (2^(firstBits h))) (b : NoMin n Q (2^(lastBits M M h))) :
    Test le P Q (firstBits h) (lastBits M M h) (precisionBits M h) := by
  unfold Layout.familySet at law
  rw [radial_eq] at law
  intro x hx y hy
  have H := a.tail hx
  have J := b.tail hy
  have ca := project_cont le
  apply projected_contact H J ca ca le_rfl le_rfl
  exact law.certificate H J ca ca le_rfl le_rfl (part_open n P x) (part_open n Q y)
    (Layout.fst_cont n m) (Layout.snd_cont n m)
    (Layout.presents le (locus n P) (locus n Q) (penalty 0) (penalty 0))

variable {X : Type} {s : X → Word} {n m : X → ℕ} {P Q : X → Term}

theorem ordered_space (hn : Space s (fun x => ones (n x)))
    (hm : Space s (fun x => ones (m x)))
    (hp : Space s (fun x => (P x).toData.toBits))
    (hq : Space s (fun x => (Q x).toData.toBits))
    (le : ∀ x, m x ≤ n x) :
    ∃ R S L : X → ℕ, Short s R ∧ Short s S ∧ Short s L ∧
      ∀ x, Test (le x) (P x) (Q x) (R x) (S x) (L x) := by
  obtain ⟨M,h,hM,hh,law⟩ := Layout.laws hn hm hp hq (radial_space hn) (radial_space hn) le
  obtain ⟨d,hd,a⟩ := floor_space hn hp
  obtain ⟨e,he,b⟩ := floor_space hn hq
  let H := fun x => h x + d x + e x
  obtain ⟨hr,hl,hs⟩ := dyadic_space hM hM ((hh.add hd).add he)
  refine ⟨_,_,_,hr,hs,hl,fun x => test (le x) ((law x).increase (h':=H x) ?_)
    ((a x).increase ?_) ((b x).increase ?_)⟩
  · unfold H
    omega
  · apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    unfold firstBits
    omega
  · apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    simp only [lastBits,precisionBits,evalBits,firstBits]
    omega

def same {m n : ℕ} (le : m ≤ n) (P : Term) (R S L : ℕ) (x y : Vec n) :=
  ClosePair (part n P x) (part n P y) (penalty 0) (penalty 0)
    (project le) (project le) (2^R) (2^S) ((2^L : ℝ)⁻¹)

theorem incident_space (hn : Space s (fun x => ones (n x)))
    (hm : Space s (fun x => ones (m x)))
    (hp : Space s (fun x => (P x).toData.toBits))
    (le : ∀ x, m x ≤ n x) :
    ∃ R S L : X → ℕ, Short s R ∧ Short s S ∧ Short s L ∧
      ∀ x, ∀ a ∈ locus (n x) (P x), ∀ b ∈ locus (n x) (P x),
        Signs.incident (project (le x) '' part (n x) (P x) a)
          (project (le x) '' part (n x) (P x) b) ↔
        same (le x) (P x) (R x) (S x) (L x) b a ∨
        same (le x) (P x) (R x) (S x) (L x) a b := by
  obtain ⟨R,S,L,hr,hs,hl,h⟩ := ordered_space hn hm hp hp le
  exact ⟨R,S,L,hr,hs,hl,fun x a ha b hb => or_congr (h x b hb a ha) (h x a ha b hb)⟩

#print axioms ordered_space
#print axioms incident_space
end
end FiniteDrawing.FiniteZero.ContactRadius
