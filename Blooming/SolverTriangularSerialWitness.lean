import SolverTriangularSerialPark
import SolverTriangularSerialPad

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Serial
open Complexity Bridge.GateInit Bridge.Emit
open FiniteDrawing.Compile.Serial (Computes)
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open scoped Classical
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 512

open Bridge
open Source.Marked (Edges Gates net)
open ForkRelay (owner Uses Link slot)
open ForkTransfer (E V G)
variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}

theorem Listed.any {A : Ω → Type} [∀ x, Layout (A x)] [∀ x, SerialTag (A x)]
    [∀ x, Fintype (A x)] (l : Listed s A) (p : ∀ x, A x → Prop)
    (t : Computes (Computes.extend s (labels A)) (fun y => [decide (p y.1 y.2)])) :
    Computes s (fun x => [decide (∃ i, p x i)]) := by
  have u := (l.subtype p t).card
  apply (u.map (head_poly polyTime_id)).change
  intro x
  have e : (∃ i, p x i) ↔ 0 < Fintype.card (Subtype (p x)) := by
    rw [Fintype.card_pos_iff]
    exact ⟨fun ⟨i,h⟩ => ⟨⟨i,h⟩⟩,fun ⟨i⟩ => ⟨i.val,i.property⟩⟩
  dsimp only
  cases h : Fintype.card (Subtype (p x)) with
  | zero =>
    have z : ¬ ∃ i, p x i := by rw [e,h]; omega
    simp [z,ones]
  | succ d =>
    have z : ∃ i, p x i := by rw [e,h]; omega
    simp [z,ones,List.replicate_succ]

def mark (k : ℕ) (test a : Bool) (c : SignedBand) : Bool :=
  match c with
  | none => false
  | some (b,d) => decide (role (some d) = k ∧ (test = true → a = b))

private theorem mark_spec {A B : Type} (N : Network A B) (a : A → Bool)
    (i : A) (j : B) (k : ℕ) (p : 0 < k) (test : Bool) :
    mark k test (a i) (contact N i j) =
      decide (role ((N.gate j).band i) = k ∧ (test = true → N.inward a j i)) := by
  unfold contact
  cases (N.gate j).band i with
  | none => simp [mark,role,ne_of_lt p]
  | some d =>
    dsimp only [Option.map_some,mark]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    rfl

private theorem agreeDecision {p q : Prop} {d : Decidable p} {e : Decidable q}
    (t : p ↔ q) : @decide p d = @decide q e := by
  cases propext t
  rw [Subsingleton.elim d e]

theorem findWire (h : Computes s (fun x => NCLWord.encode (I x)))
    (ord : ∀ x, Policy (I x)) {j : ∀ x, Rows (I x)}
    (b : Computes s (fun x => code (j x))) (k : ℕ) (p : 0 < k) (test : Bool) :
    Computes s (fun x => [decide (witness ((padded (I x)).gate (j x))
      (fun i => test = true → (padded (I x)).inward (init (I x)) (j x) i) k)]) := by
  let A := fun x => Bits (I x)
  let c := labels A
  let F := fun x i => role (((padded (I x)).gate (j x)).band i) = k ∧
    (test = true → (padded (I x)).inward (init (I x)) (j x) i)
  suffices u : Computes (Computes.extend s c)
      (fun y => [@decide (F y.1 y.2) (Classical.propDecidable _)]) by
    apply ((innerBoard h).1.any F u).change
    intro x
    simp only [List.cons.injEq,and_true]
    exact agreeDecision Iff.rfl
  have d := bitReader (h.weaken c) (q:=fun y => y.2) (Computes.inner s c)
  have z := padReader (h.weaken c) (fun y => ord y.1) (q:=fun y => y.2)
    (j:=fun y => j y.1) (Computes.inner s c) (b.weaken c)
  apply (d.choose (z (fun v => [mark k test true v])) (z (fun v => [mark k test false v]))).change
  intro y
  have e := mark_spec (padded (I y.1)) (init (I y.1)) y.2 (j y.1) k p test
  dsimp only [F]
  cases g : init (I y.1) y.2 <;>
    simp only [List.headD_cons,Bool.false_eq_true,ite_false,ite_true,List.cons.injEq,and_true]
  all_goals
    rw [g] at e
    rw [Bool.eq_iff_iff,e]
    simp only [decide_eq_true_eq]

#print axioms findWire
end FreeNet.Distributed.Twelve.ShellScale.Code.Serial
