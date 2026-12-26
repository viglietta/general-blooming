import StripExactSamples

noncomputable section
namespace PairedInteger.Strip.Start
open Complexity FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open SaddleMount.Strip.Source (wire sourceRadius boardWidth explicit_scale)
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512

variable {X : Type} {s : X → Word} {n : X → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
  {l : ∀ x, Row (I x)} {k : ∀ x, Col (I x)}
  (h : Start s I) (p : Computes s (fun x => Serial.code (l x)))
  (q : Computes s (fun x => Serial.code (k x)))

include h p q

theorem shift : Exact s (fun x => (board (I x)).shift (l x) (k x)) := by
  let o := fun x => ShellScale.Schedule.ranking (I x)
  have a := (addressBook h).left o (l:=l) p
  have b := (addressBook h).right o (k:=k) q
  have g := Flag.ofTest (Slot.guard a b)
  have t := Slot.level a b
  have u := ((h.radius.pow 45).mul (((Exact.numeral s 1000).mul h.depth).raised t)).div
    (Exact.numeral s 40)
  have v := ((Exact.numeral s 3).div (Exact.numeral s 128)).neg.mul (h.radius.pow 44)
  exact Exact.branch g u v

theorem cellL :
    Cell s (r:=fun x => sourceRadius (wire (I x)))
      (fun i => (board (I i)).leftStrip (l i)) k := by
  have a := Serial.cells h (fun i => Serial.ordered (I i)) (l:=l) (k:=k) p q
  have t (x) := (ShellScale.Rational.band_cost (padded (I x)) (selector (I x)) (Twelve.marked (I x))
    (l x) (k x)).2
  exact ⟨(h.col (k:=k) q).site,
    Exact.decoded (a.map (fun z => (sndBand z).lo)) (k:=4) (fun x => (t x).1),
    Exact.decoded (a.map (fun z => (sndBand z).hi)) (k:=4) (fun x => (t x).2),
    h.shift (l:=l) (k:=k) p q⟩

theorem cellR :
    Cell s (r:=fun x => sourceRadius (wire (I x)))
      (fun i => (board (I i)).rightStrip (k i)) l := by
  have a := Serial.cells h (fun i => Serial.ordered (I i)) (l:=l) (k:=k) p q
  have t (x) := (ShellScale.Rational.band_cost (padded (I x)) (selector (I x)) (Twelve.marked (I x))
    (l x) (k x)).1
  exact ⟨(h.row (l:=l) p).site,
    Exact.decoded (a.map (fun z => (fstBand z).lo)) (k:=4) (fun x => (t x).1),
    Exact.decoded (a.map (fun z => (fstBand z).hi)) (k:=4) (fun x => (t x).2),
    h.shift (l:=l) (k:=k) p q⟩

omit q in
theorem left :
    Samples s (r:=fun x => sourceRadius (wire (I x)))
      (fun i => (board (I i)).leftStrip (l i)) := by
  refine ⟨readBladeL (l:=l) h (fun i => Serial.ordered (I i))
    (fun i => explicit_scale (I i)) h.oldRadius h.oldDepth p,h.row (l:=l) p,?_⟩
  intro Y u v b j z
  exact (h.lift v b).cellL (l:=fun y => l (v y)) (k:=j) (p.lift v b) z

omit p in
theorem right :
    Samples s (r:=fun x => sourceRadius (wire (I x)))
      (fun i => (board (I i)).rightStrip (k i)) := by
  refine ⟨readBladeR (k:=k) h (fun i => Serial.ordered (I i))
    (fun i => explicit_scale (I i)) h.oldRadius h.oldDepth q,h.col (k:=k) q,?_⟩
  intro Y u v b j z
  exact (h.lift v b).cellR (l:=j) (k:=fun y => k (v y)) z (q.lift v b)

open FreeNet.BitGrid (Height)
omit q in
theorem homeL : Exact s (fun x => Front.dial (sourceRadius (wire (I x))) (home (I x)) (.inl (l x))) := by
  have a : Exact s (fun x => readL (home (I x)) (l x)) := by
    apply Exact.decoded (Serial.leftSignal h (l:=l) p) (k:=1)
    intro x
    rcases l x with (i|i)|_|_|_|_|_
    · change Height 1 (if init (I x) i then 2 else -2)
      split
      · exact Height.two
      · exact Height.two.neg
    all_goals exact Height.zero.mono (by decide)
  exact ((h.radius.pow 27).mul a).div (Exact.numeral s 2)

omit p q h in
theorem park {A : Type} (g : Gate A) (f : A → Prop) : Height 1 (g.park f) := by
  cases g <;> simp only [Gate.park]
  all_goals try split_ifs
  all_goals first | exact Height.two | exact Height.two.neg | exact Height.zero.mono (by decide)

omit p in
theorem homeR : Exact s (fun x => Front.dial (sourceRadius (wire (I x))) (home (I x)) (.inr (k x))) := by
  have a : Exact s (fun x => readR (home (I x)) (k x)) := by
    apply Exact.decoded (Serial.rightSignal h (fun i => Serial.ordered (I i)) (k:=k) q) (k:=1)
    intro x
    rcases k x with (j|j)|_|_|_
    · exact park ((padded (I x)).gate j) ((padded (I x)).inward (init (I x)) j)
    all_goals exact Height.zero.mono (by decide)
  exact ((h.radius.pow 27).mul a).div (Exact.numeral s 2)

#print axioms left
#print axioms right
#print axioms homeL
#print axioms homeR
end PairedInteger.Strip.Start
end
