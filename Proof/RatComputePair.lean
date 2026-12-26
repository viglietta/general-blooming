import RatComputeGeometry
import IntegerTrianglePair

namespace PairedInteger
open Complexity FiniteDrawing.Compile.Serial SaddleMount EffectivePlane ExplicitNormal TrianglePair

def boundaryCode (b : Boundary) :=
  pairWords (pairWords (ecode (b.a,b.b)) (ecode (b.c,b.d)))
    (pairWords (ecode (b.ab,b.ac)) (ecode (b.bd,b.cd)))

def requestCode (z : Request) :=
  pairWords (ecode (z.f,z.l)) (pairWords (ecode (z.r,z.g)) (ecode (z.u,z.v)))

def tripleCode (t : Triple) :=
  pairWords (planeCode t.base) (pairWords (planeCode t.left) (planeCode t.right))

def instructionCode (x : Request × Bool) := pairWords (requestCode x.1) [x.2]

def trailStep (b : Boundary) (x : Request × Bool) :=
  if x.2 then childA b x.1 else childB b x.1

abbrev BoundaryQ {X : Type} (s : X → Word) (b : X → Boundary) :=
  Computes s (fun i => boundaryCode (b i))

abbrev RequestQ {X : Type} (s : X → Word) (b : X → Request) :=
  Computes s (fun i => requestCode (b i))

abbrev TripleQ {X : Type} (s : X → Word) (b : X → Triple) :=
  Computes s (fun i => tripleCode (b i))

variable {X : Type} {s : X → Word} {surface : X → Boundary} {z : X → Request} {k : X → Triple}

section
variable {av bv cv dv ab ac bd cd : X → V} {p q r : X → Plane}

theorem BoundaryQ.mk (a : VecQ s av) (b : VecQ s bv) (c : VecQ s cv) (d : VecQ s dv)
    (e : VecQ s ab) (f : VecQ s ac) (g : VecQ s bd) (h : VecQ s cd) :
    BoundaryQ s (fun i => ⟨av i,bv i,cv i,dv i,ab i,ac i,bd i,cd i⟩) :=
  ((a.pair b).pair (c.pair d)).pair ((e.pair f).pair (g.pair h))

theorem RequestQ.mk (a : VecQ s av) (b : VecQ s bv) (c : VecQ s cv) (d : VecQ s dv)
    (e : VecQ s ab) (f : VecQ s ac) :
    RequestQ s (fun i => ⟨av i,bv i,cv i,dv i,ab i,ac i⟩) :=
  (a.pair b).pair ((c.pair d).pair (e.pair f))

theorem TripleQ.mk (f : PlaneQ s p) (g : PlaneQ s q) (h : PlaneQ s r) :
    TripleQ s (fun i => ⟨p i,q i,r i⟩) := f.pair (g.pair h)

end

theorem BoundaryQ.a (f : BoundaryQ s surface) : VecQ s (fun i => (surface i).a) := f.fst.fst.fst
theorem BoundaryQ.b (f : BoundaryQ s surface) : VecQ s (fun i => (surface i).b) := f.fst.fst.snd
theorem BoundaryQ.c (f : BoundaryQ s surface) : VecQ s (fun i => (surface i).c) := f.fst.snd.fst
theorem BoundaryQ.d (f : BoundaryQ s surface) : VecQ s (fun i => (surface i).d) := f.fst.snd.snd
theorem BoundaryQ.ab (f : BoundaryQ s surface) : VecQ s (fun i => (surface i).ab) := f.snd.fst.fst
theorem BoundaryQ.ac (f : BoundaryQ s surface) : VecQ s (fun i => (surface i).ac) := f.snd.fst.snd
theorem BoundaryQ.bd (f : BoundaryQ s surface) : VecQ s (fun i => (surface i).bd) := f.snd.snd.fst
theorem BoundaryQ.cd (f : BoundaryQ s surface) : VecQ s (fun i => (surface i).cd) := f.snd.snd.snd

theorem RequestQ.f (h : RequestQ s z) : VecQ s (fun i => (z i).f) := h.fst.fst
theorem RequestQ.l (h : RequestQ s z) : VecQ s (fun i => (z i).l) := h.fst.snd
theorem RequestQ.r (h : RequestQ s z) : VecQ s (fun i => (z i).r) := h.snd.fst.fst
theorem RequestQ.g (h : RequestQ s z) : VecQ s (fun i => (z i).g) := h.snd.fst.snd
theorem RequestQ.u (h : RequestQ s z) : VecQ s (fun i => (z i).u) := h.snd.snd.fst
theorem RequestQ.v (h : RequestQ s z) : VecQ s (fun i => (z i).v) := h.snd.snd.snd

theorem TripleQ.base (f : TripleQ s k) : PlaneQ s (fun i => (k i).base) := f.fst
theorem TripleQ.left (f : TripleQ s k) : PlaneQ s (fun i => (k i).left) := f.snd.fst
theorem TripleQ.right (f : TripleQ s k) : PlaneQ s (fun i => (k i).right) := f.snd.snd

theorem TripleQ.point (f : TripleQ s k) : VecQ s (fun i => (k i).point) :=
  f.base.meet f.left f.right

theorem BoundaryQ.front (f : BoundaryQ s surface) (g : RequestQ s z) :
    TripleQ s (fun i => TrianglePair.front (surface i) (z i)) :=
  TripleQ.mk (f.ab.pencil f.a f.b g.f) (f.ac.pencil f.a f.c g.l)
    (f.bd.pencil f.b f.d g.r)

theorem BoundaryQ.back (f : BoundaryQ s surface) (g : RequestQ s z) :
    TripleQ s (fun i => TrianglePair.back (surface i) (z i)) :=
  let h := f.front g
  TripleQ.mk (f.cd.pencil f.c f.d g.g) (h.left.normal.pencil f.c h.point g.u)
    (h.right.normal.pencil f.d h.point g.v)

theorem BoundaryQ.childA (f : BoundaryQ s surface) (g : RequestQ s z) :
    BoundaryQ s (fun i => TrianglePair.childA (surface i) (z i)) :=
  let h := f.front g
  let j := f.back g
  BoundaryQ.mk f.a h.point f.c j.point h.base.normal f.ac j.left.normal j.base.normal

theorem BoundaryQ.childB (f : BoundaryQ s surface) (g : RequestQ s z) :
    BoundaryQ s (fun i => TrianglePair.childB (surface i) (z i)) :=
  let h := f.front g
  let j := f.back g
  BoundaryQ.mk f.b h.point f.d j.point h.base.normal f.bd j.right.normal j.base.normal

theorem BoundaryQ.step {x : X → Request × Bool} (f : BoundaryQ s surface)
    (g : Computes s (fun i => instructionCode (x i))) :
    BoundaryQ s (fun i => trailStep (surface i) (x i)) := by
  have h : RequestQ s (fun i => (x i).1) := g.fst
  apply (g.snd.choose (f.childA h) (f.childB h)).change
  intro i
  simp only [trailStep,List.headD_cons,apply_ite boundaryCode]
  rfl

theorem trail_program : ∃ u : Word → Word, PolyTime u ∧ ∀ b : Boundary, ∀ x : Request × Bool,
    u (pairWords (boundaryCode b) (instructionCode x)) = boundaryCode (trailStep b x) := by
  let input := fun x : Boundary × (Request × Bool) => pairWords (boundaryCode x.1) (instructionCode x.2)
  have l : BoundaryQ input Prod.fst := (Computes.source input).fst
  have r : Computes input (fun x => instructionCode x.2) := (Computes.source input).snd
  obtain ⟨u,t,h⟩ := l.step r
  exact ⟨u,t,fun b x => h (b,x)⟩

#print axioms BoundaryQ.front
#print axioms BoundaryQ.back
#print axioms BoundaryQ.childA
#print axioms BoundaryQ.childB
#print axioms trail_program
end PairedInteger
