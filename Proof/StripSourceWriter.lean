import StripSourceMarks
import GridIndexedPrefix

namespace SaddleMount.Strip.Source.Order
open EffectivePlane Station

def count (M : ℕ) := 5*M+16
def pins (s : ℚ) (right : Bool) (k M : ℕ) (i : Fin (count M)) :=
  Station.pin s right k (divider right M i.val)
def line (s : ℚ) (right : Bool) (k M : ℕ) := rim s right k (terminal right M)
def panels (s : ℚ) (right : Bool) (k M : ℕ) :=
  frontPlanes (base s k) (pins s right k M) (fun _ => crease k)
def traces (a n : Plane) (k : ℕ) (bs : List Plane) :=
  List.ofFn (fun j : Fin (bs.length+1) => path (bs.take j.val) a (fresh (parameter k) a n))
def strips (s : ℚ) (right : Bool) (k M : ℕ) :=
  traces (base s k) (line s right k M) k (panels s right k M)

end SaddleMount.Strip.Source.Order

namespace PairedInteger
open Complexity ConvexUnfolding SaddleMount ExplicitNormal EffectivePlane Strip Strip.Source
open FiniteDrawing.Binary (pack)
open FiniteDrawing.Compile.Serial (Computes)

variable {X : Type} {s : X → Word} {a n : X → Plane} {bs : X → List Plane}
  {k M i : X → ℕ} {v : X → ℚ}

theorem Tally.orderCount (h : Tally s M) : Tally s (fun x => Order.count (M x)) :=
  ((Tally.const s 5).mul h).add (Tally.const s 16)

theorem Tally.terminal (h : Tally s M) (right : Bool) :
    Tally s (fun x => Order.terminal right (M x)) :=
  ((Tally.const s 20).mul h).add (Tally.const s (if right then 64 else 46))

theorem Tally.divider (h : Tally s M) (right : Bool) (u : Tally s i) :
    Tally s (fun x => Order.divider right (M x) (i x)) := by
  have t := ((Tally.const s 10).mul h).add (Tally.const s (if right then 31 else 14))
  have d := (Tally.const s 2).mul u
  apply (((Tally.const s right.toNat).add d).add (t.when_lt d t d)).change
  intro x
  dsimp only [Order.divider,Order.reserve]
  rw [min_def]
  split_ifs <;> first | rfl | (congr 2; omega)

theorem trace_table (f : PlaneQ s a) (g : PlaneQ s n) (b : Tally s k)
    (h : Computes s (fun x => pack planeCode (bs x))) :
    Computes s (fun x => pack planeCode (Order.traces (a x) (n x) (k x) (bs x))) := by
  let m := fun x => (bs x).length+1
  let idx := Computes.num (n:=m)
  let ctx := Computes.extend s idx
  have d : Tally s m := (packedLength h).add (Tally.const s 1)
  have q : Tally ctx (fun y => y.2.val) := Computes.inner s idx
  have t := PathList.take_of (s:=ctx) (A:=fun _ => Plane) (c:=fun _ => planeCode)
    (l:=fun y => bs y.1) (h.weaken idx) q (fun y => Nat.le_of_lt_succ y.2.isLt)
  have base : PlaneQ ctx (fun y => a y.1) := f.weaken idx
  have init : PlaneQ ctx (fun y => fresh (parameter (k y.1)) (a y.1) (n y.1)) :=
    (f.stripFresh g b.stripParameter).weaken idx
  apply (packedRange (code:=planeCode) d (fun x j =>
    Strip.path ((bs x).take j.val) (a x) (fresh (parameter (k x)) (a x) (n x)))
    (base.path init t)).change
  intro x
  rw [PathList.range_eq]
  rfl

theorem Q.orderPins (f : Q s v) (right : Bool) (b : Tally s k) (h : Tally s M) :
    Computes s (fun x => pinTable (Order.pins (v x) right (k x) (M x)) (fun _ => crease (k x))) := by
  let m := fun x => Order.count (M x)
  let idx := Computes.num (n:=m)
  let ctx := Computes.extend s idx
  have d : Tally s m := h.orderCount
  have q : Tally ctx (fun y => y.2.val) := Computes.inner s idx
  have t : Tally ctx (fun y => M y.1) := h.weaken idx
  have r : Q ctx (fun y => v y.1) := f.weaken idx
  have c : Tally ctx (fun y => k y.1) := b.weaken idx
  have p := r.pin right c (t.divider right q)
  apply (packedRange (code:=pinCode) d (fun x j =>
    (Order.pins (v x) right (k x) (M x) j,crease (k x))) (p.pair c.crease)).change
  intro x
  rw [PathList.range_eq]
  rfl

def sideCode (v : ℚ) (right : Bool) (k M : ℕ) :=
  pairWords (planeCode (Order.line v right k M))
    (pairWords (pinTable (Order.pins v right k M) (fun _ => crease k))
      (pairWords (pack planeCode (Order.panels v right k M))
        (pack planeCode (Order.strips v right k M))))

theorem Q.orderSide (f : Q s v) (right : Bool) (b : Tally s k) (h : Tally s M) :
    Computes s (fun x => sideCode (v x) right (k x) (M x)) := by
  have a := f.base b
  have l := f.rim right b (h.terminal right)
  have p := f.orderPins right b h
  have z := front_time a p
  have t := trace_table a l b z
  exact l.pair (p.pair (z.pair t))

def supportCode (N M j : ℕ) :=
  let v := radial N
  let k := shellBits N j
  pairWords (stripScale N j) (pairWords (planeCode (Station.base v k))
    (pairWords (sideCode v false k M) (sideCode v true k M)))

theorem code_time {N j : X → ℕ} (d : Tally s N) (h : Tally s M) (p : Tally s j) :
    Computes s (fun x => supportCode (N x) (M x) (j x)) := by
  have b := d.shellBits p
  have f := d.sourceRadius
  exact (d.stripScale p).pair ((f.base b).pair
    ((f.orderSide false b h).pair (f.orderSide true b h)))

theorem from_data {n z : X → ℕ} {F : ∀ x, SingleCut.Instance (n x)}
    (h : Computes s (fun x => FreeNet.Source.Wire.wiring (F x))) (p : Tally s z) :
    Computes s (fun x => supportCode (wire (F x)) (FreeNet.Distributed.Twelve.size (F x)) (z x)) :=
  code_time (N:=fun x => wire (F x)) (Tally.length h) (SourceCount.size_time h) p

abbrev Y := (Σ m : ℕ, SingleCut.Instance m) × ℕ
def src := fun i : Y => pairWords (Bridge.NCLWord.encode i.1.2) (Bridge.Emit.ones i.2)
theorem data_time : Computes src (fun i => FreeNet.Source.Wire.wiring i.1.2) :=
  ((Computes.source src).fst.map FreeNet.Source.Wire.writer_poly).change
    (fun i => FreeNet.Source.Wire.writer_spec i.1.2)

theorem assembled_time : Computes src (fun i =>
    supportCode (wire i.1.2) (FreeNet.Distributed.Twelve.size i.1.2) i.2) :=
  from_data (s:=src) (z:=Prod.snd) (n:=fun i => i.1.1) (F:=fun i => i.1.2) data_time
    (show Tally src Prod.snd from (Computes.source src).snd)

theorem dispatch (S T : ∀ m, SingleCut.Instance m → ℕ → Word)
    (h : Computes (fun i : Y => S i.1.1 i.1.2 i.2) (fun i => T i.1.1 i.1.2 i.2)) :
    ∃ u : Word → Word, PolyTime u ∧ ∀ {m : ℕ} (I : SingleCut.Instance m) (j : ℕ),
      u (S m I j) = T m I j := by
  obtain ⟨u,hu,e⟩ := h
  exact ⟨u,hu,fun {m} I j => e (⟨m,I⟩,j)⟩

theorem supports_program :
    ∃ u : Word → Word, PolyTime u ∧ ∀ {m : ℕ} (I : SingleCut.Instance m) (j : ℕ),
      u (pairWords (Bridge.NCLWord.encode I) (Bridge.Emit.ones j)) =
        supportCode (wire I) (FreeNet.Distributed.Twelve.size I) j := by
  exact dispatch (fun _ I j => pairWords (Bridge.NCLWord.encode I) (Bridge.Emit.ones j))
    (fun _ I => supportCode (wire I) (FreeNet.Distributed.Twelve.size I)) assembled_time

#print axioms supports_program
end PairedInteger
