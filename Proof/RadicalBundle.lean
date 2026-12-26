import RadicalProgram
import SolverSmallUniform

noncomputable section
namespace PairedInteger.Radical
open Complexity (Word)
open ConvexUnfolding FreeNet.BitGrid
open SaddleMount.EffectivePlane SaddleMount.TrianglePair.Approx.Quant
open FiniteDrawing.Compile.Serial (Computes)
variable {X : Type} {s : X → Word} {f g : X → ℝ}


open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Serial (Layout Listed list labels)
open Bridge.Emit (ones ones_length)

theorem part_length {J : Type} (n : J → ℕ) (l : List J) (i : J) (h : i ∈ l) :
    n i ≤ (l.flatMap (fun j => ones (n j))).length := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,ones_length]
    rcases List.mem_cons.mp h with e|e
    · rw [e]; exact Nat.le_add_right _ _
    exact (ih e).trans (Nat.le_add_left _ _)

variable {A : X → Type} [∀ x, Layout (A x)] [∀ x, SerialTag (A x)]

theorem envelope (E : Listed s A) {n : (Σ x, A x) → ℕ}
    (r : Tally (Computes.extend s (labels A)) n) :
    ∃ k : X → ℕ, Tally s k ∧ ∀ x (i : A x), n ⟨x,i⟩ ≤ k x := by
  have t := Computes.many (fun x (i : A x) => ones (n ⟨x,i⟩)) E.words r
  exact ⟨_,Tally.length t,fun x i => part_length (fun j => n ⟨x,j⟩) (list (A x)) i (Serial.total i)⟩

theorem bundle (E : Listed s A) {r : ∀ x, A x → ℝ}
    (p : ∀ x i, 0 < r x i)
    (w : Readable (Computes.extend s (labels A)) (fun x => r x.1 x.2)) :
    ∃ b : X → ℝ, Readable s b ∧ ∀ x, 0 < b x ∧ ∀ i, b x < r x i := by
  obtain ⟨n,t,h⟩ := w.self.1.lower (fun i => p i.1 i.2)
  obtain ⟨k,g,j⟩ := envelope E t
  refine ⟨fun x => step (k x+1), (Readable.rational (readTiny (g.add (Tally.const s 1)))).change
    (fun i => tiny_eq _),fun x => ⟨step_pos _,fun i => ?_⟩⟩
  change step (k x+1) < _
  rw [halve]
  exact (half_lt_self (step_pos _)).trans_le ((step_down (j x i)).trans (h ⟨x,i⟩).2)

#print axioms bundle
end PairedInteger.Radical
end
