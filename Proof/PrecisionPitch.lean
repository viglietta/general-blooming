import PrecisionData

noncomputable section
namespace TriangleTree.Book.Jacket.Repaired.NumericInput
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge PairedInteger PairedInteger.Radical
open FiniteDrawing.Compile.Serial (Computes)
open SaddleMount.EffectivePlane
open Comparisons Comparisons.Wing Comparisons.Pattern Book.Attach Scale
open Crossing.Canonical
open scoped Classical
set_option maxHeartbeats 560000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {X : Type} {s : X → Word} {n : X → ℕ} {I : ∀ x, SingleCut.Instance (n x)}


theorem qmin {a b : X → ℚ} (u : Q s a) (v : Q s b) : Q s (fun x => min (a x) (b x)) := by
  apply (Q.ite (u.le v) u v).change
  intro x
  dsimp only
  split
  · rw [min_eq_left ‹_›]
  rw [min_eq_right (le_of_not_ge ‹_›)]

theorem qmax {a b : X → ℚ} (u : Q s a) (v : Q s b) : Q s (fun x => max (a x) (b x)) := by
  apply (Q.ite (u.le v) v u).change
  intro x
  dsimp only
  split
  · rw [max_eq_right ‹_›]
  rw [max_eq_left (le_of_not_ge ‹_›)]

theorem cost {m k : X → ℕ} (h : Tally s m) (g : Tally s k) :
    Q s (fun i => number (m i) (k i)) := by
  let C := Q.const s
  have H := (C 640).mul ((h.asRat.add g.asRat).add (C 1))
  have a := ((C 2).mul H).mul H
  have c := (((C 4).mul a).mul H).add (H.mul (C 10000))
  have u := (C 2).mul (C 10000)
  have v := c.add u
  have l := (C 300).mul H
  have q := ((a.mul (C 1)).add (v.mul (C 1))).add (l.mul (C 1))
  have p := ((a.mul (C 1)).add (v.mul H)).add (l.mul H)
  have d := (C 2).mul (p.add c)
  have rest := ((d.add d).add (H.mul u)).add (H.mul u)
  have t := (C 2).mul q
  have y := (C 2).mul p
  have mov := qmax (qmax (t.add t) (y.add y)) (rest.add (C 20000))
  have prec := (((C 1).add mov).add ((C 24).mul mov)).add rest
  exact ((C 2).mul (prec.add (C 2))).add ((C 8).mul
    ((((C 2).mul ((h.asRat.add (C 1)).pow 2)).add ((C 2).mul ((g.asRat.add (C 1)).pow 2))).add (C 1)))

open ShellScale (bound)

theorem radius_cost (h : Computes s (fun x => FreeNet.Source.Wire.wiring (I x))) :
    Q s (fun x => tiny (ShellScale.bits (bound (I x)))) := by
  have a := (Tally.const s 20).mul ((Tally.length h).add (Tally.const s 40))
  have t : Tally s (fun x => bound (I x)+1) := by
    unfold bound ShellScale.cap
    exact (a.add (Tally.const s 65)).add (Tally.const s 1)
  have b : Tally s (fun x => ShellScale.bits (bound (I x))) := by
    unfold ShellScale.bits
    exact (Tally.const s 100).mul (t.mul t)
  exact readTiny b

theorem exact_parameter (h : Computes s (fun x => NCLWord.encode (I x))) :
    ∃ q : X → ℚ, Q s q ∧ ∀ i, Crossing.Canonical.parameter (I i) = (q i:ℝ) := by
  have a := radius_cost (I:=I) ((h.map FreeNet.Source.Wire.writer_poly).change
    fun x => FreeNet.Source.Wire.writer_spec (I x))
  have b := Serial.board h
  have c := cost b.1.card b.2.1.card
  have d := links_read h
  have e : Tally s (fun x => Fintype.card (Edge (links (I x)))) := (edgeList d).card
  have k := (Tally.const s 4).mul d
  have p := e.asRat.inv.div ((Q.const s 4).mul (k.add (Tally.const s 2)).asRat)
  have t := qmin a ((qmin (p.div (Q.const s 32)) ((Q.const s 1).div (Q.const s 512))).div c)
  refine ⟨_,t,fun i => ?_⟩
  rw [Crossing.Canonical.parameter,Crossing.error,Book.Output.quota_eq,Wing.margin]
  push_cast
  rw [number_cast,tiny_eq]
  rfl

#print axioms exact_parameter
end TriangleTree.Book.Jacket.Repaired.NumericInput
end
