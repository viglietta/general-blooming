import GridAnchoredTime
import GridComplete

noncomputable section
namespace PairedInteger.Anchored
open Complexity ConvexUnfolding SaddleMount ExplicitNormal EffectivePlane TrianglePair.Approx Grid.Anchored
open FiniteDrawing.Compile.Serial (Computes)
open FiniteDrawing.Binary (pack)
open TriangleTree.Deform
open Bridge.Emit (ones)

def input (vs : List V) (a b c d : Fin vs.length) (e r : ℕ) :=
  pairWords (gridInput e vs) (pairWords (ones r) (pairWords
    (pairWords (ones a.val) (ones b.val)) (pairWords (ones c.val) (ones d.val))))

def result (vs : List V) (a b c d : Fin vs.length) (e r : ℕ) (B : ℕ) :=
  cloud B (r+e+1) (vs.length.log2.succ+3) a b c d (lift ∘ vs.get)
    (Grid.Anchored.index a b c d Fin.val)

def precision (n e r B : ℕ) := width B (r+e+1) (n.log2.succ+3)

theorem guarantee {B : ℕ} {vs : List V} {a b c d : Fin vs.length} {r : ℕ} (e : ℕ)
    (bound : ∀ i, ‖lift (vs.get i)‖ ≤ (2:ℝ)^B)
    (hd : Four.distinct (a,b,c,d)) (h : Frame r (lift ∘ vs.get) a b c d) :
    let q := result vs a b c d e r B
    Grid.Robust e B (precision vs.length e r B) (lift ∘ vs.get) q ∧
      q a = vs.get a ∧ q b = vs.get b ∧ q c = vs.get c ∧ q d = vs.get d := by
  have v := indexed hd Fin.val_injective (fun i => Grid.rank_size i.isLt)
  have z := h.mono (show r ≤ r+e+1 by omega)
  have l : Function.Injective lift := by
    intro x y eq
    simpa only [lift,Prod.ext_iff,Rat.cast_inj] using eq
  obtain ⟨u₁,u₂,u₃,u₄⟩ := unchanged v B z
  exact ⟨precise v bound z (by omega),l u₁,l u₂,l u₃,l u₄⟩

variable {X : Type} {s : X → Word} {vs : X → List V} {a b c d : ∀ x, Fin (vs x).length}
  {e r B : X → ℕ}

theorem time (u : Computes s (fun x => pack vcode (vs x)))
    (ha : Tally s (fun x => (a x).val)) (hb : Tally s (fun x => (b x).val))
    (hc : Tally s (fun x => (c x).val)) (hd : Tally s (fun x => (d x).val))
    (he : Tally s e) (hr : Tally s r) (ht : Tally s B) :
    Computes s (fun x => pack vcode ((List.finRange (vs x).length).map
      (result (vs x) (a x) (b x) (c x) (d x) (e x) (r x) (B x)))) := by
  let num := fun x => (vs x).length
  let idx := Computes.num (n:=num)
  let src := Computes.extend s idx
  have h₁ : VecQ s (fun x => (vs x).get (a x)) := packedEntry (i:=a) u ha
  have h₂ : VecQ s (fun x => (vs x).get (b x)) := packedEntry (i:=b) u hb
  have h₃ : VecQ s (fun x => (vs x).get (c x)) := packedEntry (i:=c) u hc
  have h₄ : VecQ s (fun x => (vs x).get (d x)) := packedEntry (i:=d) u hd
  have hv : Tally src (fun y => y.2.val) := Computes.inner s idx
  have hv' : VecQ src (fun y => (vs y.1).get y.2) :=
    packedEntry (s:=src) (xs:=fun y => vs y.1) (i:=fun y => y.2) (u.weaken idx) hv
  have id := Tally.index (s:=src) (m:=fun y => num y.1)
    (a:=fun y => a y.1) (b:=fun y => b y.1) (c:=fun y => c y.1) (d:=fun y => d y.1)
    (u:=fun y => y.2) (ha.weaken idx) (hb.weaken idx) (hc.weaken idx) (hd.weaken idx) hv
  have p := (hr.add he).add (Tally.const s 1)
  have k := (packedLength u).bits.add (Tally.const s 3)
  apply packedRange (code:=vcode) (packedLength u)
    (fun x => result (vs x) (a x) (b x) (c x) (d x) (e x) (r x) (B x))
  exact VecQ.anchored (h₁.weaken idx) (h₂.weaken idx) (h₃.weaken idx) (h₄.weaken idx)
    hv' (ht.weaken idx) (p.weaken idx) (k.weaken idx) id

structure Job where
  values : List V
  a : Fin values.length
  b : Fin values.length
  c : Fin values.length
  d : Fin values.length
  target : ℕ
  anchor : ℕ

def Job.code (j : Job) := input j.values j.a j.b j.c j.d j.target j.anchor

theorem program : ∃ u : Word → Word, PolyTime u ∧
    ∀ (vs : List V) (a b c d : Fin vs.length) (e r : ℕ),
      let B := (gridInput e vs).length
      u (input vs a b c d e r) =
        pack vcode ((List.finRange vs.length).map (result vs a b c d e r B)) := by
  have h := Computes.source Job.code
  have t := time (s:=Job.code) (vs:=Job.values) (a:=Job.a) (b:=Job.b) (c:=Job.c) (d:=Job.d)
    (e:=Job.target) (r:=Job.anchor) h.fst.snd h.snd.snd.fst.fst h.snd.snd.fst.snd
    h.snd.snd.snd.fst h.snd.snd.snd.snd h.fst.fst h.snd.fst (Tally.length h.fst)
  obtain ⟨u,g,p⟩ := t
  exact ⟨u,g,fun vs a b c d e r => p ⟨vs,a,b,c,d,e,r⟩⟩

theorem algorithm : ∃ u : Word → Word, PolyTime u ∧
    ∀ (vs : List V) (a b c d : Fin vs.length) (e r : ℕ),
      Four.distinct (a,b,c,d) → Frame r (lift ∘ vs.get) a b c d →
      let B := (gridInput e vs).length
      ∃ q, u (input vs a b c d e r) = pack vcode ((List.finRange vs.length).map q) ∧
        Grid.Robust e B (precision vs.length e r B) (lift ∘ vs.get) q ∧
        q a = vs.get a ∧ q b = vs.get b ∧ q c = vs.get c ∧ q d = vs.get d := by
  obtain ⟨u,g,h⟩ := program
  exact ⟨u,g,fun vs a b c d e r hd f =>
    ⟨_,h vs a b c d e r,guarantee e (fun i => grid_extent e vs _ (List.get_mem vs i)) hd f⟩⟩

#print axioms algorithm
end PairedInteger.Anchored
end
