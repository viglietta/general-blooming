import SolverTriangularSerialProbe
import SolverTriangularSerialSub
import ForkRelayCore

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Serial
open Complexity Bridge.GateInit Bridge.Emit
open FiniteDrawing.Compile.Serial (Computes)
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open scoped Classical
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 512

open ConvexUnfolding.SectionE.RegisteredPairMaps
open Source Source.Wire SingleCut Bridge SaddleMount

variable {Ω : Type} {s : Ω → Word} {U : Type}

def Reads (s : Ω → Word) (f : Ω → U) := ∀ F : U → Word, Computes s (fun x => F (f x))

theorem Reads.const (s : Ω → Word) (a : U) : Reads s (fun _ => a) :=
  fun F => Computes.const s (F a)

theorem Reads.branch {f g : Ω → U} {b : Ω → Bool}
    (t : Computes s (fun x => [b x])) (p : Reads s f) (q : Reads s g) :
    Reads s (fun x => if b x then f x else g x) := by
  intro F
  apply (t.choose (p F) (q F)).change
  intro x
  dsimp only
  cases b x <;> rfl

theorem Reads.cond {f g : Ω → U} {P : Ω → Prop} [DecidablePred P]
    (t : Computes s (fun x => [decide (P x)])) (p : Reads s f) (q : Reads s g) :
    Reads s (fun x => if P x then f x else g x) := by
  simpa only [decide_eq_true_eq] using branch t p q

theorem Reads.checkAt {i u : Ω → Word} {d : Ω → SignedBand} {B : Band}
    (a : Computes s i) (b : Computes s u) (e : Reads s d) :
    Reads s (fun x => check (i x) (u x) B (d x)) := by
  apply Reads.cond (compare a (b.map (tail_poly polyTime_id))) _ e
  intro F
  apply (b.choose (Computes.const _ (F (some (true,B)))) (Computes.const _ (F (some (false,B))))).change
  intro x
  dsimp only
  cases (u x).headD false <;> rfl

theorem Reads.probeAt {i g : Ω → Word} (h : Computes s i) (t : Computes s g) :
    Reads s (fun x => probe (i x) (g x)) := by
  have u := t.map (tail_poly polyTime_id)
  have v := u.map (tail_poly polyTime_id)
  have a := v.map firstWord_polyTime
  have b := (v.map secondWord_polyTime).map firstWord_polyTime
  have c := ((v.map secondWord_polyTime).map secondWord_polyTime).map firstWord_polyTime
  have d := Reads.const s (none : SignedBand)
  exact Reads.branch (t.map (head_poly polyTime_id))
    (Reads.branch (u.map (head_poly polyTime_id))
      (Reads.checkAt h a (Reads.checkAt h b (Reads.checkAt h c d)))
      (Reads.checkAt h a (Reads.checkAt h b (Reads.checkAt h c d))))
    (Reads.branch (u.map (head_poly polyTime_id)) (Reads.checkAt h v d) d)

variable {n : Ω → ℕ} {I : ∀ x, Instance (n x)} {i : ∀ x, Marked.Edges (I x)}

theorem contacts (h : Computes s (fun x => NCLWord.encode (I x)))
    (a : Computes s (fun x => code (i x))) {j : ∀ x, Marked.Gates (I x)}
    (b : Computes s (fun x => code (j x))) :
    Reads s (fun x => contact (Marked.net (I x)) (i x) (j x)) :=
  fun F => (Reads.probeAt a (record h (j:=j) b) F).change fun _ => congrArg F (probe_eq _ _ _)

theorem uses (h : Computes s (fun x => NCLWord.encode (I x)))
    (a : Computes s (fun x => code (i x))) :
    Listed s (fun x => ForkRelay.Uses (Marked.net (I x)) (i x)) := by
  let c := labels (fun x => Marked.Gates (I x))
  apply (gates h).subtype (fun x j => (((Marked.net (I x)).gate j).band (i x)).isSome)
  have t := contacts (h.weaken c) (i:=fun y => i y.1) (a.weaken c) (j:=fun y => y.2)
    (Computes.inner s c)
  apply (t (fun z => [z.isSome])).change
  intro y
  simp [contact]

#print axioms uses
end FreeNet.Distributed.Twelve.ShellScale.Code.Serial
