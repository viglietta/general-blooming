import PrecisionData
import SolverFanWritePaint
import SolverFanBridgeExtent

noncomputable section
namespace PairedInteger.Radical
open Complexity (Word)
open ConvexUnfolding FreeNet.BitGrid
open SaddleMount.EffectivePlane SaddleMount.TrianglePair.Approx.Quant
open FiniteDrawing.Compile.Serial (Computes)
variable {X : Type} {s : X → Word} {f g : X → ℝ}


open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open TriangleTree TriangleTree.Book TriangleTree.Book.Jacket
open Output (plus)
open Bridge Bridge.GateInit Bridge.Emit
open Serial (labels code Listed)
open scoped Classical
set_option maxHeartbeats 430000
set_option synthInstance.maxSize 512

theorem flat_unique {A : Type} (l : List A) (w : A → Word) (i : A) (e : i ∈ l) (k : l.Nodup)
    (h : ∀ j, j ≠ i → w j = []) : l.flatMap w = w i := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [List.flatMap_cons]
    rcases List.nodup_cons.mp k with ⟨z,n⟩
    rcases List.mem_cons.mp e with rfl|r
    · have t := List.flatMap_eq_nil_iff.mpr (show ∀ j ∈ l, w j = [] from
        fun j u => h j (by intro H;exact z (H ▸ u)))
      rw [t,List.append_nil]
    rw [h a (by intro H;exact z (H.symm ▸ r)),List.nil_append,ih r n]

section
variable {n : X → ℕ}
variable {A : X → Type} [∀ x, Fintype (A x)] [∀ x, Serial.Layout (A x)] [∀ x, SerialTag (A x)]
    {L : ∀ x, Layout (A x) (n x)} {shaft : ∀ x, Option (A x) → ℝ}
    {loose : ∀ x, Fin (n x+1) → ℝ}

theorem record (r : Listed s A)
    (z : Count s (fun x => ((L x).atSide none).val))
    (y : Count (Output.family s A) (fun t => ((L t.1).atSide (some t.2)).val))
    (a : Tame s (fun x => shaft x none))
    (b : Tame (Output.family s A) (fun t => shaft t.1 (some t.2)))
    (c : Tame (Output.family s (fun x => Fin (n x+1))) (fun t => loose t.1 t.2)) :
    Tame (Output.family s (fun x => Fin (n x+1)))
      (fun t => (L t.1).paint (shaft t.1) (loose t.1) t.2) := by
  let D := labels (fun x => Fin (n x+1))
  have u := Computes.outer s D
  have k : Count (Computes.extend s D) (fun t => t.2.val) := Computes.inner s D
  let E := fun t : Sigma (fun x => Fin (n x+1)) => A t.1
  let p := fun w : Sigma E => (⟨w.1.1,w.2⟩ : Sigma A)
  have e := (u.weaken (labels E)).pair (Computes.inner (Computes.extend s D) (labels E))

  let P := fun t : Sigma (fun x => Fin (n x+1)) => ∃ j : A t.1, (L t.1).atSide (some j) = t.2
  let item := fun t (j : E t) => if ((L t.1).atSide (some j)).val = t.2.val
    then [true] ++ code j else []
  let scan := fun t => (Serial.list (E t)).flatMap (item t)
  have read : Computes (Computes.extend s D) scan := by
    apply Computes.many item (r.lift Sigma.fst u).words
    apply ((Count.eq (y.lift p e) (k.weaken (labels E))).choose
      ((Computes.const _ [true]).cat (Computes.inner _ (labels E))) (Computes.const _ [])).change
    intro t
    simp [item,p,Serial.labels,List.headD]
  have good (t : Sigma (fun x => Fin (n x+1))) (j : A t.1) (w : (L t.1).atSide (some j) = t.2) :
      scan t = true :: code j := by
    have b : ∀ i, i ≠ j → item t i = [] := by
      intro i ne
      apply ite_eq_right
      exact fun g => ne (Option.some.inj ((L _).inj ((Fin.ext g).trans w.symm)))
    exact (flat_unique _ _ j (Serial.total j) (Serial.nodup _) b).trans (by simp [item,w])
  apply Tame.of_parts (P:=P) read
  · intro t
    by_cases h : P t
    · obtain ⟨j,w⟩ := h
      rw [good t j w]
      exact iff_of_true rfl ⟨j,w⟩
    have z : scan t = [] := List.flatMap_eq_nil_iff.mpr (fun j _ =>
      ite_eq_right (fun l => h ⟨j,Fin.ext l⟩))
    rw [z]
    exact iff_of_false (by decide) h
  · let sel := fun t : Subtype P => (⟨t.val.1,t.property.choose⟩ : Sigma A)
    have g := (u.pair (read.map (tail_poly Complexity.polyTime_id))).lift
      (Subtype.val : Subtype P → _) (Computes.source _)
    have v : Computes (fun t : Subtype P => Computes.extend s D t.val)
        (fun t => Output.family s A (sel t)) := by
      apply g.change
      intro t
      rw [good t.val _ t.property.choose_spec]
      rfl
    apply (b.lift sel v).change
    rintro ⟨t,w⟩
    dsimp only [sel]
    have q := w.choose_spec
    exact ((Layout.paint_hinge (L t.1) (shaft t.1) (loose t.1) (some w.choose)).symm.trans
      (congrArg ((L t.1).paint (shaft t.1) (loose t.1)) q))
  have other := Numeric.FreeNet.Distributed.Twelve.ShellScale.Code.Scalar.branch
    (Count.eq (z.weaken D) k) (a.lift Sigma.fst u) c
  apply (other.lift Subtype.val (Computes.source _)).change
  rintro ⟨t,w⟩
  dsimp only
  rw [Layout.paint_value,Finset.sum_eq_zero,add_zero]
  exact fun i _ => ite_eq_right (fun e => w ⟨i,Fin.ext e⟩)
end

#print axioms record
end PairedInteger.Radical
end
