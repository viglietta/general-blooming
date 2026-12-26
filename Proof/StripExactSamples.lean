import StripExactRail

noncomputable section
namespace PairedInteger.Strip
open Complexity FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open FiniteDrawing.Compile.Serial (Computes)
open SaddlePolygon SaddlePolygon.Boundary
open scoped Classical
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512

variable {X Y : Type} {s : X → Word} {u : Y → Word} {r : X → ℝ}
  {A B : X → Type} [∀ x, Serial.Layout (A x)] [∀ x, Serial.Layout (B x)]
  {v : ∀ x, A x ⊕ B x}

theorem Exact.sumCases (h : Computes s (fun x => Serial.code (v x)))
    (f : ∀ x, A x ⊕ B x → ℝ)
    (l : Exact (Computes.extend s (Serial.labels A)) (fun p => f p.1 (.inl p.2)))
    (d : Exact (Computes.extend s (Serial.labels B)) (fun p => f p.1 (.inr p.2))) :
    Exact s (fun i => f i (v i)) := by
  obtain ⟨a,t,e⟩ := l
  obtain ⟨b,w,y⟩ := d
  let q := fun x => Sum.elim (fun j => a ⟨x,j⟩) (fun k => b ⟨x,k⟩)
  refine ⟨fun x => q x (v x),Serial.readSum (A:=A) (B:=B) (v:=v) h
    (fun x i => qcode (q x i)) t w,fun i => ?_⟩
  dsimp only
  cases v i with
  | inl j => exact e ⟨i,j⟩
  | inr j => exact y ⟨i,j⟩

theorem XY.sumCases (h : Computes s (fun x => Serial.code (v x)))
    (f : ∀ x, A x ⊕ B x → Point)
    (l : XY (Computes.extend s (Serial.labels A)) (fun p => f p.1 (.inl p.2)))
    (d : XY (Computes.extend s (Serial.labels B)) (fun p => f p.1 (.inr p.2))) :
    XY s (fun i => f i (v i)) :=
  ⟨Exact.sumCases (A:=A) (B:=B) (v:=v) h (fun x a => (f x a).1) l.x d.x,
    Exact.sumCases (A:=A) (B:=B) (v:=v) h (fun x a => (f x a).2) l.y d.y⟩

variable {J : X → Type} {D : ∀ i, Twelve.Strip (r i) (J i)} {j : ∀ i, J i}

structure Cell (s : X → Word) {r : X → ℝ} {J : X → Type}
    (D : ∀ i, Twelve.Strip (r i) (J i)) (j : ∀ i, J i) : Prop where
  site : Exact s (fun i => (D i).site (j i))
  lo : Exact s (fun i => ((D i).band (j i)).lo)
  hi : Exact s (fun i => ((D i).band (j i)).hi)
  shift : Exact s (fun i => (D i).shift (j i))

theorem Cell.dot (h : Cell s D j) (a : Axis s (r:=r) (fun i => (D i).toRail))
    {w : X → ℝ} (t : Exact s w) : XY s (fun i => (D i).dot (j i) (w i)) := by
  have m := ((Exact.numeral s 2).mul (a.radius.pow 20)).mul h.site
  have z := (a.radius.pow 20).mul ((h.site.pow 2).sub (a.site.pow 2))
  exact ⟨t,a.orient.mul ((m.mul t).add ((z.sub (m.mul h.site)).add h.shift))⟩

variable [∀ i, Serial.Layout (J i)] [∀ i, SerialTag (J i)] [∀ i, Fintype (J i)]

structure Samples (s : X → Word) {r : X → ℝ} {J : X → Type}
    [∀ i, Serial.Layout (J i)] [∀ i, SerialTag (J i)]
    (D : ∀ i, Twelve.Strip (r i) (J i)) : Prop where
  labels : BladeData s D
  axis : Axis s (r:=r) (fun i => (D i).toRail)
  atCell : ∀ {Y : Type} {u : Y → Word} (v : Y → X), Computes u (fun y => s (v y)) →
    ∀ j : ∀ y, J (v y), Computes u (fun y => Serial.code (j y)) →
      Cell u (fun y => D (v y)) j

namespace Samples
variable (d : Samples s D)
include d

omit [∀ i, Fintype (J i)] in
theorem lift (v : Y → X) (b : Computes u (fun y => s (v y))) :
    Samples u (fun y => D (v y)) :=
  ⟨d.labels.lift v b,d.axis.lift v b,
    fun z h j q => d.atCell (v ∘ z) (b.lift z h) j q⟩

theorem sample {c : X → Bool} (w : Computes s (fun i => Serial.code (j i)))
    (p : Computes s (fun i => [c i])) : XY s (fun i => (D i).sampleAt (j i) (c i)) := by
  have e := d.atCell id (Computes.source s) j w
  have a := d.axis
  have f := a.radius.pow 24
  have t := a.radius.pow 26
  have u := (Exact.one s).div (Exact.numeral s 32)
  have v := e.site.add (f.mul e.lo)
  exact XY.branch (d.labels.compress (j:=j) w p)
    (XY.branch (Flag.bit p) (e.dot a (v.add t)) (e.dot a (v.sub t)))
    (XY.branch (Flag.bit p) (e.dot a (e.site.add (f.mul (e.hi.add u))))
      (e.dot a (e.site.add (f.mul (e.lo.sub u)))))

theorem address {t : ∀ i, Twelve.Strip.Tap (J i)}
    (a : Computes s (fun i => Serial.code (t i))) :
    XY s (fun i => (D i).location (t i)) := by
  let L := Serial.labels (fun _ : X => Bool)
  let R := Serial.labels (fun x => J x × Bool)
  apply XY.sumCases (A:=fun _ => Bool) (B:=fun i => J i × Bool) (v:=t) a
    (fun i z => (D i).location z)
  · let w := Computes.extend s L
    have e := d.axis.lift Sigma.fst (Computes.outer s L)
    have q := (Exact.one w).div (Exact.numeral w 2)
    have h : Computes w (fun y => [y.2]) := Computes.inner s L
    exact XY.branch (Flag.bit h) (Axis.joint (D:=fun y : Σ _ : X, Bool => D y.1) e q.neg)
      (Axis.joint (D:=fun y : Σ _ : X, Bool => D y.1) e q)
  have h : Computes (Computes.extend s R)
      (fun y => pairWords (Serial.code y.2.1) [y.2.2]) := Computes.inner s R
  exact (d.lift Sigma.fst (Computes.outer s R)).sample
    (j:=fun y => y.2.1) (c:=fun y => y.2.2) h.fst h.snd

theorem vertex (j : ∀ i, (D i).sampledPolygon.poly.Index (D i).sampledPolygon.edge)
    (w : Tally s (fun i => (j i).val)) :
    XY s (fun i => ((D i).sampledPolygon.poly.labels (D i).sampledPolygon.edge (j i)).val) := by
  let U := fun i => Twelve.Strip.Tap (J i)
  let c := Serial.labels U
  have h := d.labels.catalog
  have a := h.good Sigma.fst (Computes.outer s c) (fun y => y.2) (Computes.inner s c)
  have b := h.indexOf Sigma.fst (Computes.outer s c) (fun y => y.2) (Computes.inner s c)
  have p := a.both (Flag.eq b (w.weaken c))
  have z := (d.lift Sigma.fst (Computes.outer s c)).address (t:=fun y => y.2) (Computes.inner s c)
  let f := fun (g : Point → ℝ) i (k : U i) =>
    if (D i).catalog.good k ∧ (D i).catalog.indexOf k = (j i).val
    then g ((D i).location k) else 0
  exact ⟨(Exact.total h.ls (f Prod.fst) (Exact.branch p z.x (Exact.zero _))).change
      (fun i => (D i).catalog.read (j i) Prod.fst),
    (Exact.total h.ls (f Prod.snd) (Exact.branch p z.y (Exact.zero _))).change
      (fun i => (D i).catalog.read (j i) Prod.snd)⟩

#print axioms vertex
end Samples
end PairedInteger.Strip
end
