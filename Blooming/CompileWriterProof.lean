import CompileWriter

namespace FiniteDrawing.Compile.Walk
open Complexity ConvexUnfolding Bridge.GateInit Bridge.SourceSpace
open Bridge.Emit (ones ones_length)
open SectionE.RegisteredPairMaps SectionF.RegisteredIteration
open FreeNet.Physical
open Register (count)
open Serial
variable {V : Type} {n : ℕ} (e : V ≃ Fin n)
def Consecutive (f : Formula) (w : Fin (count f) → V) (p : ℕ) :=
  ∀ i, (e (w i)).val = p + i.val

theorem root (f : Formula) (w : Fin (count f) → V) (p : ℕ) (h : Consecutive e f w p) :
    (e (w (pinRoot f))).val = p := by
  rw [h]
  cases f <;> rfl

theorem split (o : Op) (l r : Formula) (w : Fin (count (.node o l r)) → V) (p : ℕ)
    (h : Consecutive e (.node o l r) w p) :
    Consecutive e l (pinLeft l r w) (p+1) ∧
    Consecutive e r (pinRight l r w) (p+1+count l) := by
  constructor
  · intro i
    exact (h (Fin.castAdd (count r) (Fin.natAdd 1 i))).trans (Nat.add_assoc p 1 i.val).symm
  · intro i
    apply (h (Fin.natAdd (1+count l) i)).trans
    simp [Nat.add_assoc]

theorem series_ok (f : Formula) (w : Fin (count f) → V) (p k : ℕ)
    (h : Consecutive e f w p) (hk : count f ≤ k) :
    series f p k = form e (pinTest f w) := by
  induction f generalizing p k with
  | literal s a b =>
    have u := root e _ w p h
    rw [series_literal,← u]
    exact literal_ok e s a b w
  | node o l r hl hr =>
    obtain ⟨al,ar⟩ := split e o l r w p h
    rw [count] at hk
    cases k with
    | zero => omega
    | succ k =>
      have op := operator_ok e o l r (pinLeft l r w (pinRoot l)) (pinRight l r w (pinRoot r))
        (w (pinRoot (.node o l r)))
      rw [root e _ _ _ al,root e _ _ _ ar,root e _ _ _ h] at op
      rw [series_node,hl _ _ _ al (by omega),hr _ _ _ ar (by omega),suffix,left_ok,
        Scan.size_ok,Indexed.ones_add,Indexed.ones_add,op,pinTest,← Serial.both,← Serial.both]
      simp only [two,List.append_assoc,pinOut,List.cons_append,List.nil_append]

theorem writer_ok (f : Formula) (w : Fin (count f) → V) (p : ℕ)
    (h : Consecutive e f w p) :
    writer (pairWords f.code (ones p)) = form e (pinTest f w) := by
  rw [writer_at]
  exact series_ok e f w p _ h (Register.linear f)

#print axioms writer_ok
end FiniteDrawing.Compile.Walk
