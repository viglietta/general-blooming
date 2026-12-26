import StripExactCells

noncomputable section
namespace PairedInteger.Strip
open Complexity FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open SaddleMount.Strip.Source (wire sourceRadius boardWidth explicit_scale)
open FiniteDrawing.Compile.Serial (Computes)
open SaddleKin
open scoped Classical
set_option maxHeartbeats 160000
set_option synthInstance.maxSize 512

variable {X : Type} {s : X → Word} {r t : X → ℝ}
    {R : ∀ i, Rail (r i)} {P : X → SaddlePolygon.Point}

structure Solid (s : X → Word) (p : X → V) : Prop where
  x : Exact s (fun i => (p i).x)
  y : Exact s (fun i => (p i).y)
  z : Exact s (fun i => (p i).z)

namespace Solid
variable {a b c : X → V}
theorem plus (p : Solid s a) (q : Solid s b) : Solid s (fun i => add (a i) (b i)) :=
  ⟨p.x.add q.x,p.y.add q.y,p.z.add q.z⟩

theorem minus (p : Solid s a) (q : Solid s b) : Solid s (fun i => sub (a i) (b i)) :=
  ⟨p.x.sub q.x,p.y.sub q.y,p.z.sub q.z⟩

theorem scale (p : Solid s a) (q : Exact s t) : Solid s (fun i => sm (t i) (a i)) :=
  ⟨q.mul p.x,q.mul p.y,q.mul p.z⟩

theorem square (p : Solid s a) : Exact s (fun i => sq (a i)) :=
  ((p.x.mul p.x).add (p.y.mul p.y)).add (p.z.mul p.z)

theorem wedge (p : Solid s a) (q : Solid s b) : Solid s (fun i => cross (a i) (b i)) :=
  ⟨(p.y.mul q.z).sub (p.z.mul q.y),(p.z.mul q.x).sub (p.x.mul q.z),(p.x.mul q.y).sub (p.y.mul q.x)⟩

theorem motion (p : Solid s a) (o : Solid s b) (q : Exact s t) (v : Solid s c) :
    Solid s (fun i => turn (a i) (b i) (t i) (c i)) := by
  have d := (Exact.one s).add (p.square.mul (q.pow 2))
  have f := ((Exact.numeral s 2).mul q).div d
  have g := ((Exact.numeral s 2).mul (q.pow 2)).div d
  have e := v.minus o
  have w := p.wedge e
  exact o.plus (e.plus ((w.scale f).plus ((p.wedge w).scale g)))

theorem vector (p : Solid s a) :
    ∃ q : X → SaddleMount.ExplicitNormal.V, VecQ s q ∧
      ∀ i, SaddleMount.EffectivePlane.lift (q i) = coords (a i) := by
  obtain ⟨u,g,l⟩ := p.x
  obtain ⟨v,h,m⟩ := p.y
  obtain ⟨w,d,t⟩ := p.z
  exact ⟨_,VecQ.mk g h d,fun i => Prod.ext (l i) (Prod.ext (m i) (t i))⟩

theorem sumCases {A B : X → Type} [∀ x, Serial.Layout (A x)] [∀ x, Serial.Layout (B x)]
    {v : ∀ x, A x ⊕ B x} (h : Computes s (fun x => Serial.code (v x)))
    (f : ∀ x, A x ⊕ B x → V)
    (l : Solid (Computes.extend s (Serial.labels A)) (fun p => f p.1 (.inl p.2)))
    (d : Solid (Computes.extend s (Serial.labels B)) (fun p => f p.1 (.inr p.2))) :
    Solid s (fun i => f i (v i)) :=
  ⟨Exact.sumCases (A:=A) (B:=B) (v:=v) h (fun x a => (f x a).x) l.x d.x,
    Exact.sumCases (A:=A) (B:=B) (v:=v) h (fun x a => (f x a).y) l.y d.y,
    Exact.sumCases (A:=A) (B:=B) (v:=v) h (fun x a => (f x a).z) l.z d.z⟩

end Solid

namespace Axis
variable (a : Axis s R)
include a

theorem dir (d : Side) : Solid s (fun i => Front.axis d (R i)) := by
  have h := (a.radius.pow 10).mul ((Exact.one s).sub a.slope)
  cases d
  · exact ⟨a.slope.neg,(Exact.one s).neg,h⟩
  · exact ⟨Exact.one s,a.slope,h⟩

theorem hinge (d : Side) : Solid s (fun i => Front.hinge d (R i) 0) := by
  have u := Exact.zero s
  have z := a.intercept.add (a.slope.mul u)
  have h := (Exact.one s).div (a.radius.pow 3)
  have b := a.radius.pow 10
  cases d
  · exact ⟨z,u,h.add (b.mul (z.sub u))⟩
  · exact ⟨u,z,h.add (b.mul (u.sub z))⟩

theorem sheet (d : Side) (p : XY s P) : Solid s (fun i => Front.lift d (R i) (P i)) := by
  have b := ((Exact.numeral s 2).mul (a.radius.pow 20)).mul a.site
  have e := b.mul (a.radius.pow 10)
  have f := (((Exact.one s).sub e).mul a.slope).add e
  have g := a.site.add (f.mul p.x)
  have q := b.mul p.y
  cases d
  · exact ⟨g.add q,p.x,p.y⟩
  · exact ⟨p.x,g.sub q,p.y⟩

theorem move (d : Side) (p : XY s P) (w : Exact s t) :
    Solid s (fun i => Front.move d (R i) (t i) (P i)) :=
  (a.dir d).motion (a.hinge d) w (a.sheet d p)
end Axis

variable {n : X → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
  {l : ∀ x, Row (I x)} {k : ∀ x, Col (I x)}
  {b : ∀ x, Blade (I x)} {j : X → ℕ}

def initial {m : ℕ} (I : SingleCut.Instance m) := Front.dial (sourceRadius (wire I)) (home I)
def view {m : ℕ} (I : SingleCut.Instance m) (i : Tile I) :=
  tileView (ShellScale.Schedule.build I) (explicit_scale I) (initial I) i
def bladeVertex {m : ℕ} (I : SingleCut.Instance m) (i : Blade I) (v : ℕ) :=
  Front.put (ShellScale.Schedule.build I) (explicit_scale I) (initial I) i
    ((view I (.inr i)).atNum v)

theorem Samples.atNum {J : X → Type} {D : ∀ i, Twelve.Strip (r i) (J i)}
    [∀ i, Serial.Layout (J i)] [∀ i, SerialTag (J i)] [∀ i, Fintype (J i)]
    (h : Samples s D) (p : Tally s j) :
    XY s (fun i => (View.mk _ (D i).sampledPolygon.poly (D i).sampledPolygon.edge).atNum (j i)) := by
  let W := fun i => View.mk _ (D i).sampledPolygon.poly (D i).sampledPolygon.edge
  have t : Tally s (fun i => (W i).size) := h.labels.catalog.size
  apply h.vertex (fun i => (W i).select (j i))
  apply (Count.branch (Count.lt p t) p (Count.const s 0)).change
  intro i
  dsimp only [View.select]
  split <;> rfl

theorem Start.blade (a : Start s I) (w : Computes s (fun i => Serial.code (b i))) (p : Tally s j) :
    Solid s (fun i => bladeVertex (I i) (b i) (j i)) := by
  let L := fun x => Row (I x)
  let R := fun x => Col (I x)
  apply Solid.sumCases (A:=L) (B:=R) (v:=b) w (fun i z => bladeVertex (I i) z (j i))
  · let c := Serial.labels L
    have h := a.lift Sigma.fst (Computes.outer s c)
    have d := Computes.inner s c
    have t := h.left (l:=fun y => y.2) d
    have v := h.homeL (l:=fun y => y.2) d
    have e := t.axis.move .left (t.atNum (p.weaken c)) v
    simpa only [bladeVertex,Front.put,view,tileView,initial,Sum.elim_inl,Sum.elim_inr,
      Front.blade,Board.generators,Scheme.sheet,Scheme.rowSheet,Scheme.rawHead,board,Board.leftStrip,Board.bladeL] using e
  let c := Serial.labels R
  have h := a.lift Sigma.fst (Computes.outer s c)
  have d := Computes.inner s c
  have t := h.right (k:=fun y => y.2) d
  have v := h.homeR (k:=fun y => y.2) d
  have e := t.axis.move .right (t.atNum (p.weaken c)) v
  simpa only [bladeVertex,Front.put,view,tileView,initial,Sum.elim_inl,Sum.elim_inr,
    Front.blade,Board.generators,Scheme.sheet,Scheme.colSheet,Scheme.rawHead,board,Board.rightStrip,Board.bladeR] using e

#print axioms Start.blade
end PairedInteger.Strip
end
