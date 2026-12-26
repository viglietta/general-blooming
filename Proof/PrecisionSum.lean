import PrecisionData
import StripSourceStationTime

noncomputable section
namespace PairedInteger.Radical
open Complexity
open ConvexUnfolding FreeNet.BitGrid
open SaddleMount.EffectivePlane SaddleMount.TrianglePair.Approx.Quant
open FiniteDrawing.Compile.Serial (Computes)
variable {X : Type} {s : X → Word} {f g : X → ℝ}

open scoped Classical
variable {J : X → Type} {r : X → ℝ} {a b : ∀ x, J x → ℝ}

open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Serial (Layout Listed list labels)
open FiniteDrawing.Binary (pack)
variable {E : X → Type} [∀ x, Fintype (E x)] [∀ x, Layout (E x)] [∀ x, SerialTag (E x)]


theorem q_total (l : Listed s E) {u : ∀ x, E x → ℚ}
    (h : Q (Computes.extend s (labels E)) (fun z => u z.1 z.2)) :
    Q s (fun x => ∑ i, u x i) := by
  have a : Computes s (fun x => pack qcode ((list (E x)).map (u x))) := by
    apply (Computes.many (fun x i => pairWords (qcode (u x i)) []) l.words
      (h.pair (Computes.const _ []))).change
    exact fun x => pack_rows _ _ _
  apply (Q.sum_list a).change
  intro x
  have k : (list (E x)).toFinset = Finset.univ := by
    ext i
    exact iff_of_true (List.mem_toFinset.mpr (Serial.total i)) (Finset.mem_univ _)
  apply congrArg qcode
  dsimp only
  rw [← k,List.sum_toFinset (u x) (Serial.nodup _)]
  exact List.sum_eq_foldl.symm

theorem budget_error {ι : Type} [Fintype ι] {a b : ι → ℝ} (n : ℕ)
    (h : ∀ i, |a i-b i| ≤ step (n+Fintype.card ι)) :
    |(∑ i, a i)-(∑ i, b i)| ≤ step n := by
  rw [←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun i _ => h i)).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm]
  have l : (Fintype.card ι:ℝ) ≤ 2^Fintype.card ι := by exact_mod_cast (Nat.lt_two_pow_self (n:=Fintype.card ι)).le
  exact (mul_le_mul_of_nonneg_left l (step_pos _).le).trans_eq (rescale _ _)

theorem total_approx (l : Listed s E) {u : ∀ x, E x → ℝ}
    (h : Tame (Computes.extend s (labels E)) (fun z => u z.1 z.2)) :
    Approx s (fun x => ∑ i, u x i) := by
  intro n t
  obtain ⟨a,p,e⟩ := h.self.2 ((t.add l.card).weaken (labels E))
  refine ⟨_,q_total l (u:=fun x i => a ⟨x,i⟩) p,fun x => ?_⟩
  rw [Rat.cast_sum]
  exact budget_error _ (fun i => e ⟨x,i⟩)

theorem total (l : Listed s E) {u : ∀ x, E x → ℝ}
    (h : Tame (Computes.extend s (labels E)) (fun z => u z.1 z.2))
    (b : Control s (fun x => ∑ i, u x i)) :
    Tame s (fun x => ∑ i, u x i) := by
  constructor
  intro Y v j p
  have w := h.lift (fun z : Σ y, E (j y) => ⟨j z.1,z.2⟩)
    ((p.weaken (labels (fun y => E (j y)))).pair (Computes.inner v _))
  exact ⟨fun Z a r f g => b Z a r (j ∘ f) (p.lift f g),
    total_approx (l.lift j p) (u:=fun y => u (j y)) w⟩

#print axioms total
end PairedInteger.Radical
end
