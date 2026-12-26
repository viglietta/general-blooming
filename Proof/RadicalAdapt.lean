import RadicalTame
import SolverTriangularSerialBands
import SolverBookOutputSum
import SolverShellShiftEntry

noncomputable section
namespace PairedInteger.Radical
open Complexity (Word)
open ConvexUnfolding FreeNet.BitGrid
open SaddleMount.EffectivePlane SaddleMount.TrianglePair.Approx.Quant
open FiniteDrawing.Compile.Serial (Computes)
variable {X : Type} {s : X → Word} {f g : X → ℝ}


open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale FreeNet.Distributed.Twelve.ShellScale.Code
open Serial (Layout Listed list labels)

theorem natural {n : X → ℕ} (h : Count s n) : Tame s (fun x => (n x:ℝ)) :=
  Tame.tally h

theorem frontScale {n : X → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    (h : Computes s (fun x => Source.Wire.wiring (I x))) :
    Tame s (fun x => front (bound (I x))) := by
  have a := (Tally.const s 20).mul ((Tally.length h).add (Tally.const s 40))
  have t : Tally s (fun x => bound (I x)+1) := by
    unfold bound cap
    exact (a.add (Tally.const s 65)).add (Tally.const s 1)
  have b : Tally s (fun x => ShellScale.bits (bound (I x))) := by
    unfold ShellScale.bits
    exact (Tally.const s 100).mul (t.mul t)
  exact (Tame.rational (readTiny b)).change (fun i => tiny_eq _)

theorem fromHeight {k : ℕ} {x : ℝ} (h : Height k x) : ∃ q : ℚ, (q:ℝ) = x := by
  obtain ⟨p,q,hq,_,_,eq⟩ := h
  refine ⟨(p:ℚ)/q,?_⟩
  push_cast
  exact (div_eq_iff (by exact_mod_cast hq : (q:ℝ) ≠ 0)).mpr (eq.symm.trans (mul_comm _ _))

theorem scalar (h : Serial.Reads s f) {k : ℕ} (b : ∀ x, Height k (f x)) : Tame s f := by
  classical
  let g := fun a : ℝ => if e : Height k a then (fromHeight e).choose else (0:ℚ)
  have j : Q s (fun x => g (f x)) := h (fun z => qcode (g z))
  apply (Tame.rational j).change
  intro x
  dsimp only [g]
  rw [dite_eq_left (b x)]
  exact (fromHeight (b x)).choose_spec

open TriangleTree.Book.Output Bridge.GateInit Bridge.Emit Bridge
section
variable {A B : X → Type} [∀ x, Layout (A x)] [∀ x, Layout (B x)]

theorem select (f : ∀ x, A x ⊕ B x → ℝ)
    (u : Tame (TriangleTree.Book.Output.family s A) (fun y => f y.1 (.inl y.2)))
    (v : Tame (TriangleTree.Book.Output.family s B) (fun y => f y.1 (.inr y.2))) :
    Tame (TriangleTree.Book.Output.family s (plus A B)) (fun y => f y.1 y.2) := by
  have h := Computes.inner s (labels (plus A B))
  have t := (Computes.outer s (labels (plus A B))).pair (h.map (tail_poly Complexity.polyTime_id))
  apply Tame.of_parts (P:=fun y => y.2.isRight = true) h
  · rintro ⟨x,i|j⟩ <;> exact Iff.rfl
  · let i := fun y : {y : Sigma (plus A B) // y.2.isRight = true} =>
      (⟨y.val.1,y.val.2.getRight y.property⟩ : Sigma B)
    apply (v.lift i ((t.lift Subtype.val (Computes.source _)).change ?_)).change
    · rintro ⟨⟨x,j|k⟩,e⟩
      · contradiction
      · rfl
    rintro ⟨⟨x,j|k⟩,e⟩
    · contradiction
    · rfl
  let i := fun y : {y : Sigma (plus A B) // ¬y.2.isRight = true} =>
    (⟨y.val.1,y.val.2.getLeft (by have := y.property; simpa using this)⟩ : Sigma A)
  apply (u.lift i ((t.lift Subtype.val (Computes.source _)).change ?_)).change
  · rintro ⟨⟨x,j|k⟩,e⟩
    · rfl
    · contradiction
  rintro ⟨⟨x,j|k⟩,e⟩
  · rfl
  · contradiction

end

variable {A : X → Type} [∀ x, Layout (A x)] [∀ x, SerialTag (A x)]


theorem tameBundle (E : Listed s A) {r : ∀ x, A x → ℝ}
    (p : ∀ x i, 0 < r x i)
    (w : Tame (Computes.extend s (labels A)) (fun x => r x.1 x.2)) :
    ∃ b : X → ℝ, Tame s b ∧ ∀ x, 0 < b x ∧ ∀ i, b x < r x i := by
  obtain ⟨n,t,h⟩ := w.self.1.separated
  obtain ⟨k,g,j⟩ := envelope E t
  refine ⟨fun x => step (k x+1), (Tame.rational (readTiny (g.add (Tally.const s 1)))).change
    (fun i => tiny_eq _),fun x => ⟨step_pos _,fun i => ?_⟩⟩
  change step (k x+1) < _
  rw [halve]
  have b := h ⟨x,i⟩ (p x i).ne'
  rw [abs_of_pos (p x i)] at b
  exact (half_lt_self (step_pos _)).trans_le ((step_down (j x i)).trans b)

#print axioms tameBundle
end PairedInteger.Radical
end
