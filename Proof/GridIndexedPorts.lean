import GridIndexedCore
import QuantWingBranches

namespace SaddleMount.TrianglePair.Wing.Hub
open EffectivePlane ExplicitNormal Approx Approx.Quant Approx.Grid TriangleTree.Deform
set_option maxHeartbeats 600000

variable {α : Type} {k K b : ℕ} {g : α → V} {h : Hub α} {n m : V}

def port (h : Hub α) (g : α → V) (K : ℕ) (n m : V) (high east : Bool) : Boundary :=
  let p := h.rear g K n
  ⟨g (if high then h.b else h.a),g (if east then h.w else h.x),
    if high then p.d else p.c,if east then p.z else p.y,
    if east then m else n,if high then p.bd else p.ac,if east then p.wz else p.xy,
    if east then p.cdz else p.cdy⟩

def target (h : Hub α) (g : α → V) (high east : Bool) :=
  Tagged.quad (lift ∘ g) (if high then h.b else h.a) (if east then h.w else h.x)
    (if high then h.d else h.c) (if east then h.z else h.y)

theorem ports (t : h.Built g k (h.rear g K n))
    (l : Face (g h.a) (g h.b) (g h.x) n) (r : Face (g h.a) (g h.b) (g h.w) m)
    (high east : Bool) : Acc k (h.port g K n m high east) (h.target g high east) := by
  have e (u : V) : err (lift u) (lift u) ≤ EffectivePlane.step k ^ 2 := by
    simp [err,len,inner]; positivity
  obtain ⟨a,b,c,d⟩ := Caps.exits _ t.valid l r
  cases high <;> cases east
  · exact ⟨e _,e _,t.lower,t.west,a⟩
  · exact ⟨e _,e _,t.lower,t.east,c⟩
  · exact ⟨e _,e _,t.upper,t.west,b⟩
  exact ⟨e _,e _,t.upper,t.east,d⟩

def height (b K : ℕ) := mcost (headSize b K)

theorem port_size (h : Hub α) (K : ℕ) (u : ∀ i, Bound b (g i)) (l : Bound b n) (r : Bound b m)
    (high east : Bool) : (h.port g K n m high east).Small (height b K) := by
  let J := b+(10*K+16)
  have t : 10*K+16 ≤ J := Nat.le_add_left _ _
  have v : b ≤ J := Nat.le_add_right _ _
  have o : J ≤ mcost J := by unfold mcost pcost; omega
  have z : mcost J ≤ headSize b K := by unfold headSize mcost pcost J; omega
  have m₁ : headSize b K ≤ height b K := by unfold height mcost pcost; omega
  have m₂ : pcost J ≤ height b K := by unfold height headSize mcost pcost J; omega
  have m₃ : pcost (mcost J) ≤ headSize b K := by unfold headSize mcost J; omega
  have m₄ : pcost (headSize b K) ≤ height b K := by unfold height mcost; omega
  have c := head_height (g h.a) (g h.b) (g h.x) (g h.x) (g h.c) t
    ((u h.a).mono v) ((u h.b).mono v) (l.mono v) ((u h.x).mono v)
  have d := head_height (g h.a) (g h.b) (g h.c) (g h.c) (g h.d) (t.trans o)
    ((u h.a).mono (v.trans o)) ((u h.b).mono (v.trans o)) (l.mono (v.trans o)) (small_point c)
  have p := (v.trans o).trans z
  have q := p.trans m₁
  have a (i j : α) := head_height (g h.c) (g h.d) (g i) (g i) (g j) ((t.trans o).trans z)
    ((small_point c).mono z) (small_point d) (d.2.2.1.mono m₃) ((u i).mono p)
  have av (i : α) := (u i).mono q
  have cw := (small_point c).mono (z.trans m₁)
  have dw := (small_point d).mono m₁
  have ac := c.1.1.mono m₂
  have bd := d.1.1.mono (m₃.trans m₁)
  have x := a h.x h.y
  have w := a h.w h.z
  cases high <;> cases east
  · exact ⟨av _,av _,cw,small_point x,l.mono q,ac,x.2.2.1.mono m₄,x.1.1.mono m₄⟩
  · exact ⟨av _,av _,cw,small_point w,r.mono q,ac,w.2.2.1.mono m₄,w.1.1.mono m₄⟩
  · exact ⟨av _,av _,dw,small_point x,l.mono q,bd,x.2.2.1.mono m₄,x.1.1.mono m₄⟩
  exact ⟨av _,av _,dw,small_point w,r.mono q,bd,w.2.2.1.mono m₄,w.1.1.mono m₄⟩

#print axioms port_size
end SaddleMount.TrianglePair.Wing.Hub

namespace PairedInteger.PathList
open Complexity ConvexUnfolding SaddleMount ExplicitNormal EffectivePlane TrianglePair Wing Approx.Quant
open FiniteDrawing.Binary (pack)
open FiniteDrawing.Compile.Serial (Computes)
open Bridge.Emit (ones)

variable {X : Type} {s : X → Word} {n K : X → ℕ} {g : ∀ x, Fin (n x) → V}
    {h : ∀ x, Hub (Fin (n x))} {l r : X → V}

def hubCode {n : ℕ} (h : Hub (Fin n)) := pairWords
  (pairWords (pairWords (ones h.a.val) (ones h.b.val)) (pairWords (ones h.x.val) (ones h.w.val)))
  (pairWords (pairWords (ones h.c.val) (ones h.d.val)) (pairWords (ones h.y.val) (ones h.z.val)))

theorem port_time (t : Table s g) (m : Tally s K) (pl : VecQ s l) (pr : VecQ s r)
    (q : Computes s (fun x => hubCode (h x))) (high east : Bool) :
    BoundaryQ s (fun x => (h x).port (g x) (K x) (l x) (r x) high east) := by
  have a := t.point (a:=fun x => (h x).a) q.fst.fst.fst
  have b := t.point (a:=fun x => (h x).b) q.fst.fst.snd
  have x := t.point (a:=fun x => (h x).x) q.fst.snd.fst
  have w := t.point (a:=fun x => (h x).w) q.fst.snd.snd
  have c := t.point (a:=fun x => (h x).c) q.snd.fst.fst
  have d := t.point (a:=fun x => (h x).d) q.snd.fst.snd
  have y := t.point (a:=fun x => (h x).y) q.snd.snd.fst
  have z := t.point (a:=fun x => (h x).z) q.snd.snd.snd
  have lo := head_planes a b x x c m a b pl x
  have hi := head_planes a b c c d m a b pl lo.point
  have west := head_planes c d x x y m lo.point hi.point hi.right.normal x
  have east' := head_planes c d w w z m lo.point hi.point hi.right.normal w
  cases high <;> cases east
  · exact BoundaryQ.mk a x lo.point west.point pl lo.base.normal west.right.normal west.base.normal
  · exact BoundaryQ.mk a w lo.point east'.point pr lo.base.normal east'.right.normal east'.base.normal
  · exact BoundaryQ.mk b x hi.point west.point pl hi.base.normal west.right.normal west.base.normal
  exact BoundaryQ.mk b w hi.point east'.point pr hi.base.normal east'.right.normal east'.base.normal

#print axioms port_time
end PairedInteger.PathList
