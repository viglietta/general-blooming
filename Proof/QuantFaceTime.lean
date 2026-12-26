import QuantRouteTime

namespace PairedInteger.PathList
open Complexity ConvexUnfolding SaddleMount ExplicitNormal EffectivePlane TrianglePair Approx Quant
open FiniteDrawing.Binary (pack)
open FiniteDrawing.Compile.Serial (Computes)
open SectionF.RegisteredListFold (encodeList)

variable {X : Type} {s : X → Word} {n : X → ℕ}

section
variable {A : X → Type} {f : ∀ x, A x → Word} {l r : ∀ x, List (A x)}

theorem append (u : Computes s (fun x => pack (f x) (l x))) 
    (v : Computes s (fun x => pack (f x) (r x))) :
    Computes s (fun x => pack (f x) (l x ++ r x)) := by
  apply (u.cat v).change
  intro x
  rw [pack,pack,pack,List.map_append,concat]

theorem optional (u : Computes s (fun x => pack (f x) (l x))) {b : X → Bool}
    (t : Computes s (fun x => [b x])) :
    Computes s (fun x => pack (f x) (if b x then l x else [])) := by
  apply (t.choose u (Computes.const s [])).change
  intro x
  rw [List.headD_cons]
  split <;> rfl

end

variable {z : ∀ x, Row (Fin (n x))} {zs : ∀ x, List (Row (Fin (n x)))}

abbrev Data (s : X → Word) (z : ∀ x, Row (Fin (n x))) :=
  Computes s (fun x => rowCode (z x))

theorem Data.frame (r : Data s z) : BoundaryQ s (fun x => (z x).frame) := r.snd.snd.fst
theorem Data.front (r : Data s z) : TripleQ s (fun x => (z x).f) := r.snd.snd.snd.fst
theorem Data.back (r : Data s z) : TripleQ s (fun x => (z x).g) := r.snd.snd.snd.snd

theorem Data.a (r : Data s z) :
    Computes s (fun x => vertexCode ((z x).site.a,(z x).frame.a)) :=
  r.fst.fst.fst.pair r.frame.a

theorem Data.b (r : Data s z) :
    Computes s (fun x => vertexCode ((z x).site.b,(z x).frame.b)) :=
  r.fst.fst.snd.pair r.frame.b

theorem Data.c (r : Data s z) :
    Computes s (fun x => vertexCode ((z x).site.c,(z x).frame.c)) :=
  r.fst.snd.fst.fst.pair r.frame.c

theorem Data.d (r : Data s z) :
    Computes s (fun x => vertexCode ((z x).site.d,(z x).frame.d)) :=
  r.fst.snd.fst.snd.pair r.frame.d

theorem Data.x (r : Data s z) :
    Computes s (fun x => vertexCode ((z x).site.x,(z x).f.point)) :=
  r.fst.snd.snd.fst.pair r.front.point

theorem Data.y (r : Data s z) :
    Computes s (fun x => vertexCode ((z x).site.y,(z x).g.point)) :=
  r.fst.snd.snd.snd.pair r.back.point

theorem Data.points (r : Data s z) :
    Computes s (fun x => pack vertexCode (z x).points) :=
  r.x.pair (r.y.pair (Computes.const s []))

theorem Data.center (r : Data s z) :
    Computes s (fun x => pack triangleCode (z x).center) :=
  ((r.a.pair r.b).pair (r.x.pair r.front.base.normal)).pair
    (((r.c.pair r.d).pair (r.y.pair r.back.base.normal)).pair (Computes.const s []))

theorem Data.left (r : Data s z) :
    Computes s (fun x => pack triangleCode (z x).left) :=
  ((r.a.pair r.c).pair (r.x.pair r.front.left.normal)).pair
    (((r.c.pair r.x).pair (r.y.pair r.back.left.normal)).pair (Computes.const s []))

theorem Data.right (r : Data s z) :
    Computes s (fun x => pack triangleCode (z x).right) :=
  ((r.b.pair r.d).pair (r.x.pair r.front.right.normal)).pair
    (((r.d.pair r.x).pair (r.y.pair r.back.right.normal)).pair (Computes.const s []))

theorem Data.faces (r : Data s z) :
    Computes s (fun x => pack triangleCode (z x).faces) := by
  have l := optional (A:=fun x => Triangle (Fin (n x))) (f:=fun _ => triangleCode)
    (l:=fun x => (z x).left) (b:=fun x => (z x).capA) r.left r.snd.fst.fst
  have u := optional (A:=fun x => Triangle (Fin (n x))) (f:=fun _ => triangleCode)
    (l:=fun x => (z x).right) (b:=fun x => (z x).capB) r.right r.snd.fst.snd
  exact append (append r.center l) u

theorem all_vertices (h : Computes s (fun x => pack rowCode (zs x))) :
    Computes s (fun x => pack vertexCode ((zs x).flatMap Row.points)) := by
  let c := fun x => rowCode (m:=n x)
  have r : Data (Computes.extend s c) (n:=fun i => n i.1) (fun i => i.2) := Computes.inner s c
  exact flatten (f:=c) (l:=zs) (j:=fun x => vertexCode (m:=n x)) (fun _ => Row.points) h r.points

theorem all_faces (h : Computes s (fun x => pack rowCode (zs x))) :
    Computes s (fun x => pack triangleCode ((zs x).flatMap Row.faces)) := by
  let c := fun x => rowCode (m:=n x)
  have r : Data (Computes.extend s c) (n:=fun i => n i.1) (fun i => i.2) := Computes.inner s c
  exact flatten (f:=c) (l:=zs) (j:=fun x => triangleCode (m:=n x)) (fun _ => Row.faces) h r.faces

theorem initial_vertices {a b c d : ∀ x, Fin (n x)} {q : X → Boundary}
    (v : BoundaryQ s q) (u : Computes s (fun x => tag (a x))) (w : Computes s (fun x => tag (b x)))
    (r : Computes s (fun x => tag (c x))) (l : Computes s (fun x => tag (d x))) :
    Computes s (fun x => pack vertexCode (base (a x) (b x) (c x) (d x) (q x))) :=
  (u.pair v.a).pair ((w.pair v.b).pair ((r.pair v.c).pair ((l.pair v.d).pair (Computes.const s []))))

#print axioms all_vertices
#print axioms all_faces
end PairedInteger.PathList
