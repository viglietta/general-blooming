import IntegerTriangleHardCount
import AcyclicClip

noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Triangles
open TriangleTree TriangleTree.SmallTest
open FiniteDrawing SaddleShell Complexity Bridge
open FreeNet.Distributed.Twelve.ShellScale.Code
open scoped Classical
set_option maxHeartbeats 380000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open TriangleTree.Comparisons TriangleTree.Comparisons.Wing
open TriangleTree.Book.Output

variable {k : ℕ} (I : SingleCut.Instance k)

theorem edge_distinct {n : ℕ} {le : 18 ≤ n + 1} {e f : Pattern.Edge n}
    (u : Pattern.src le e = Pattern.src le f) (v : Pattern.dst e = Pattern.dst f) :
    e = f := by
  rcases e with i|i|i <;> rcases f with j|j|j <;>
    simp [Pattern.src,Pattern.dst,Fin.ext_iff] at * <;> omega

abbrev Board := Σ i : A I, rowPlace I i
abbrev Ordinary := Σ i : A I, {j : B I // ¬ vacant I i j}

def stamp : Ordinary I ⊕ Pattern.Edge (links I) → Board I
  | .inl x => ⟨x.1,x.2.1,Or.inl x.2.2⟩
  | .inr e => ⟨(plan I).l e,(plan I).r e,Or.inr ⟨e,rfl,rfl⟩⟩

theorem separation (x : Ordinary I) (e : Pattern.Edge (links I)) :
    stamp I (.inl x) ≠ stamp I (.inr e) := by
  intro eq
  have a : x.1 = (plan I).l e := congrArg Sigma.fst eq
  have b : x.2.1 = (plan I).r e := congrArg (fun y : Board I => y.2.1) eq
  apply x.2.2
  rw [b,a]
  exact edge_vacant I e

theorem stamp_bijective : Function.Bijective (stamp I) := by
  constructor
  · rintro (⟨i,j,h⟩|e) (⟨l,m,g⟩|f) eq
    · have u : i = l := congrArg Sigma.fst eq
      have v : j = m := congrArg (fun y : Board I => y.2.1) eq
      subst l m
      rfl
    · exact (separation I _ _ eq).elim
    · exact (separation I _ _ eq.symm).elim
    · have u : (plan I).l e = (plan I).l f := congrArg Sigma.fst eq
      have v : (plan I).r e = (plan I).r f := congrArg (fun y : Board I => y.2.1) eq
      exact congrArg Sum.inr (edge_distinct (le:=enough I)
        ((arrange I).injective u) ((target I).injective v))
  rintro ⟨i,j,(h|⟨e,rfl,rfl⟩)⟩
  · exact ⟨.inl ⟨i,j,h⟩,rfl⟩
  exact ⟨.inr e,rfl⟩

theorem ordinary_count : Fintype.card (Ordinary I) = Clipping.occupied I := by
  unfold Ordinary Clipping.occupied
  rw [Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Fintype.card_coe]
  apply Fintype.card_congr
  exact Equiv.subtypeEquiv (Equiv.refl _) (fun j => by
    simp [used,vacant]
    cases rect (padded I) (selector I) (marked I) i j <;> simp)

theorem contacts_eq :
    contacts I = Clipping.occupied I + (Clipping.nL I + Clipping.nR I - 1) := by
  have h : Fintype.card (Pattern.Edge (links I)) + 1 = Clipping.nL I + Clipping.nR I := by
    rw [Pattern.count,Fintype.card_congr (arrange I),Fintype.card_congr (target I)]
    rfl
  have a : Fintype.card (Ordinary I ⊕ Pattern.Edge (links I)) = contacts I :=
    Fintype.card_congr (Equiv.ofBijective _ (stamp_bijective I))
  rw [Fintype.card_sum,ordinary_count] at a
  omega

theorem actual_count : 4 * Fintype.card (Tag I) + 4 = Clipping.faceCount I := by
  rw [exact_count,contacts_eq]
  change 16 * _ + 8 * (Clipping.nL I + Clipping.nR I) + 20 = _
  unfold Clipping.faceCount Clipping.rimCount
  omega

theorem linear_bound :
    4 * Fintype.card (Tag I) + 4 ≤ 2560 * (Source.Wire.wiring I).length + 108852 := by
  rw [actual_count]
  exact (Clipping.table_size I).2

theorem OutputFor.face_count {i : NCLWord.Input} {w : Word} {f : File} (h : OutputFor i w f) :
    f.length = 16 * contacts i.2 + 8 * (Fintype.card (A i.2) + Fintype.card (B i.2)) + 20 ∧
    f.length ≤ 2560 * (Source.Wire.wiring i.2).length + 108852 :=
  ⟨h.count.trans (exact_count i.2),h.count.trans_le (linear_bound i.2)⟩

#print axioms OutputFor.face_count
end ContinuousBlooming.Drawings.Integer.Triangles
end
