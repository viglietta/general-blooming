import IntegerTriangleFileFold
import IntegerTriangleFileLookup
noncomputable section
namespace TriangleTree.Book.Jacket.Repaired.Transfer
open SaddleShell (Point Placement sqDist)
open Blade.Joint (Corner)
open SaddleMount.ExplicitNormal
open SaddleMount.EffectivePlane (lift)
open Development Development.Reader
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open PairedInteger Complexity
open FiniteDrawing.Binary (pack)
open FiniteDrawing.Compile.Serial (Computes)
open SaddleMount.Develop
open SaddleMount.EffectivePlane (Bound)
variable {X : Type} {s : X → Word}

def TripleRead (s : X → Word) (f : X → Corner → V) :=
  ∀ c, VecQ s (fun x => f x c)

structure PageRead (s : X → Word) (p : X → Page) : Prop where
  apex : VecQ s (fun x => (p x).a)
  lo : VecQ s (fun x => (p x).l)
  hi : VecQ s (fun x => (p x).h)
  norm : VecQ s (fun x => (p x).n)

theorem PageRead.mass {p : X → Page} (h : PageRead s p) : Q s (fun x => (p x).mass) := by
  exact ((h.lo.sub h.hi).dot ((h.apex.sub h.hi).cross h.norm)).abs

theorem PageRead.proj {p : X → Page} (h : PageRead s p) : Q s (fun x => (p x).proj) :=
  (h.apex.sub h.hi).dot (h.lo.sub h.hi)

theorem PageRead.base {p : X → Page} (h : PageRead s p) : Q s (fun x => (p x).base) :=
  h.lo.distSq h.hi

theorem vertical_time {u v : X → V} (a : VecQ s u) (b : VecQ s v) :
    VecQ s (fun x => vertical (u x) (v x)) :=
  VecQ.mk b.x ((a.z.mul b.y).add (a.y.neg.mul b.z)) ((a.z.mul b.z).sub (a.y.neg.mul b.y))

theorem equal_vec {u v : X → V} (a : VecQ s u) (b : VecQ s v) :
    Computes s (fun x => [decide (u x = v x)]) := by
  let f := fun a b : Word => [a.headD false && b.headD false]
  have k : ∀ {i j : Word → Word}, PolyTime i → PolyTime j → PolyTime (fun w => f (i w) (j w)) :=
    fun g h => Bridge.GateInit.bool_poly (· && ·) g h
  apply ((a.x.eq b.x).combine ((a.y.eq b.y).combine (a.z.eq b.z) f k) f k).change
  intro x
  simp [f,Prod.ext_iff]

variable {m : X → Reader.Matrix}

def BitsRead (s : X → Word) (m : X → Reader.Matrix) :=
  ∀ i, Computes s (fun x => [m x i])

theorem select (bits : BitsRead s m) (j : Reader.Matrix → Corner)
    {f : X → Corner → V} (h : TripleRead s f) : VecQ s (fun x => f x (j (m x))) := by
  have k (i : Corner) := Address.finite_table bits (fun b => [decide (j b = i)])
  apply ((k .apex).choose (h .apex) ((k .lo).choose (h .lo) (h .hi))).change
  intro x
  cases e : j (m x) <;> simp [e]

theorem sorted (bits : BitsRead s m) (t : Reader.Matrix → Twist)
    {f : X → Corner → V} {n : X → V} (h : TripleRead s f) (g : VecQ s n) :
    PageRead s (fun x => page (f x) (n x) (t (m x))) :=
  ⟨select bits (fun z => t z .apex) h,select bits (fun z => t z .lo) h,
    select bits (fun z => t z .hi) h,g⟩

def choice (c : Corner) (e l h : V) : V :=
  match c with
  | .apex => e
  | .lo => l
  | .hi => h

theorem oneColumn (bits : BitsRead s m)
    {p q : X → Page} (u : PageRead s p) (v : PageRead s q) (i : Corner) :
    VecQ s (fun x => column (Reader.order (m x)).2 (Reader.order (m x)).1 (p x) (q x) i) := by
  have c (j : Corner) : VecQ s (fun x => basis ((Reader.order (m x)).2 j)) :=
    Address.finite_table bits (fun t => vcode (basis ((Reader.order t).2 j)))
  have z : Q s (fun x => a (p x) (q x)) := v.mass.neg.div u.mass
  have y : Q s (fun x => b (p x) (q x)) := (v.proj.sub (z.mul u.proj)).div u.base
  have r := (((c .apex).smul z).add ((c .lo).smul y)).add
    ((c .hi).smul (((Q.const s 1).sub z).sub y))
  let F := fun x j => choice j (a (p x) (q x) • basis ((Reader.order (m x)).2 .apex) +
    b (p x) (q x) • basis ((Reader.order (m x)).2 .lo) +
    (1 - a (p x) (q x) - b (p x) (q x)) • basis ((Reader.order (m x)).2 .hi))
    (basis ((Reader.order (m x)).2 .lo)) (basis ((Reader.order (m x)).2 .hi))
  have h : TripleRead s F := by
    intro j
    cases j
    · exact r
    · exact c .lo
    exact c .hi
  apply (select bits (fun t => (Reader.order t).1.symm i) h).change
  intro x
  unfold column
  cases (Reader.order (m x)).1.symm i <;> rfl

theorem transitions (bits : BitsRead s m) {p q : X → Page} (u : PageRead s p) (v : PageRead s q) :
    Computes s (fun x => matrixCode (transition (Reader.order (m x)).2
      (Reader.order (m x)).1 (p x) (q x))) :=
  (oneColumn bits u v .apex).pair ((oneColumn bits u v .lo).pair (oneColumn bits u v .hi))

#print axioms transitions
end TriangleTree.Book.Jacket.Repaired.Transfer
end
