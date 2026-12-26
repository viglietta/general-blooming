import StripExact
import SolverTriangularSerialHome

noncomputable section
namespace PairedInteger.Strip
open Complexity FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open SaddleMount.Strip.Source (wire sourceRadius boardWidth explicit_scale radial radial_spec)
open SaddleMount.Strip.Source.Station (sign slope_spec center_spec index_spec)
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

variable {X Y : Type} {s : X → Word} {u : Y → Word} {f g r w : X → ℝ}
  {j : X → ℕ} {q : X → ℚ}

structure XY (s : X → Word) (p : X → SaddlePolygon.Point) : Prop where
  x : Exact s (fun i => (p i).1)
  y : Exact s (fun i => (p i).2)

namespace XY
variable {a b : X → SaddlePolygon.Point}

theorem branch {P : X → Prop} [DecidablePred P] (h : Flag s P) (l : XY s a) (d : XY s b) :
    XY s (fun i => if P i then a i else b i) := by
  refine ⟨(Exact.branch h l.x d.x).change ?_,(Exact.branch h l.y d.y).change ?_⟩ <;>
    intro i <;> split <;> rfl

theorem lift (h : XY s a) (l : Y → X) (k : Computes u (fun y => s (l y))) :
    XY u (fun y => a (l y)) := ⟨h.x.lift l k,h.y.lift l k⟩

end XY

theorem Exact.decoded (h : Serial.Reads s f) {k : ℕ} (b : ∀ x, BitGrid.Height k (f x)) : Exact s f := by
  have repr {z : ℝ} (m : BitGrid.Height k z) : ∃ a : ℚ, (a:ℝ) = z := by
    obtain ⟨p,q,hq,_,_,e⟩ := m
    refine ⟨(p:ℚ)/q,?_⟩
    push_cast
    exact (div_eq_iff (by exact_mod_cast hq : (q:ℝ) ≠ 0)).mpr (e.symm.trans (mul_comm _ _))
  let v := fun z => if m : BitGrid.Height k z then (repr m).choose else (0:ℚ)
  refine ⟨_,h (fun z => qcode (v z)),fun x => ?_⟩
  simp only [v,dite_eq_left (b x)]
  exact (repr (b x)).choose_spec

structure Axis (s : X → Word) {r : X → ℝ} (a : ∀ i, Rail (r i)) : Prop where
  radius : Exact s r
  orient : Exact s (fun i => (a i).s)
  site : Exact s (fun i => (a i).i)
  intercept : Exact s (fun i => (a i).I)
  slope : Exact s (fun i => (a i).A)
  center : Exact s (fun i => (a i).u)

namespace Axis
variable {a : ∀ i, Rail (r i)}
theorem lift (h : Axis s a) (l : Y → X) (k : Computes u (fun y => s (l y))) :
    Axis u (r:=fun y => r (l y)) (fun y => a (l y)) :=
  ⟨h.radius.lift l k,h.orient.lift l k,h.site.lift l k,h.intercept.lift l k,
    h.slope.lift l k,h.center.lift l k⟩

theorem station {N : X → ℕ} (S : ∀ i, Space (r i) (N i))
    (d : Bool) (o : ∀ i, w i*w i = 1) (lo : ∀ i, 1 ≤ j i) (hi : ∀ i, j i ≤ N i)
    (h : Q s q) (e : ∀ i, (q i:ℝ) = r i) (v : ∀ i, (sign d:ℝ) = w i) (p : Tally s j) :
    Axis s (r:=r) (fun i => (S i).rail (o i) (j i) (lo i) (hi i)) := by
  have k : Tally s (fun i => j i-1) := Count.sub p (Count.const s 1)
  have a := (Exact.ofQ h).change e
  have c := (Exact.ofQ (h.stationIndex d k)).change (g:=fun i => interceptAt (r i) (w i) (j i-1))
    (fun i => by rw [index_spec,e,v])
  have z := (Exact.ofQ (h.stationSlope d k)).change
    (g:=fun i => DividerSpine.slope (interceptAt (r i) (w i)) (j i-1))
    (fun i => by rw [slope_spec,e,v])
  exact ⟨a,(Exact.ofQ (Q.const s (sign d))).change v,Exact.natural p,c,
    z.div ((Exact.one s).div (a.pow 40)),(Exact.ofQ k.stationCenter).change (fun _ => center_spec _)⟩

theorem joint {J : X → Type} {D : ∀ i, Twelve.Strip (r i) (J i)}
    (h : Axis s (r:=r) (fun i => (D i).toRail)) (t : Exact s w) :
    XY s (fun i => (D i).joint (w i)) := by
  have z := (((Exact.one s).div (h.radius.pow 40)).neg.mul h.center).add t
  have b := h.intercept.add (h.slope.mul z)
  have c := (h.orient.mul (h.radius.pow 10)).mul (b.sub z)
  exact ⟨z,((Exact.one s).div (h.radius.pow 3)).add c⟩

end Axis

variable {n : X → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
  {l : ∀ x, Row (I x)} {k : ∀ x, Col (I x)}

def board {m : ℕ} (I : SingleCut.Instance m) :=
  (ShellScale.Schedule.build I).board (explicit_scale I)

def Start (s : X → Word) {n : X → ℕ} (I : ∀ x, SingleCut.Instance (n x)) :=
  Computes s (fun x => Bridge.NCLWord.encode (I x))

namespace Start
variable (h : Start s I)
include h

theorem lift (v : Y → X) (b : Computes u (fun y => s (v y))) :
    Start u (fun y => I (v y)) := Computes.lift h v b

theorem width : Tally s (fun i => wire (I i)) :=
  Tally.length (((show Computes s _ from h).map Source.Wire.writer_poly).change
    (fun i => Source.Wire.writer_spec (I i)))

theorem radius : Exact s (fun i => sourceRadius (wire (I i))) :=
  (Exact.ofQ h.width.sourceRadius).change (fun _ => radial_spec _)

theorem depth : Exact s (fun i => boardWidth (wire (I i))) :=
  (Exact.ofQ h.width.sourceWidth).change (fun _ => SaddleMount.Strip.Source.D_spec _)

theorem oldRadius : Scalar s (fun i => sourceRadius (wire (I i))) :=
  (Scalar.one s).div ((Scalar.numeral s 2).power h.width.sourceBits)

theorem oldDepth : Scalar s (fun i => boardWidth (wire (I i))) :=
  (Scalar.numeral s 12).add ((Scalar.numeral s 3).mul (Scalar.natural h.width.stations))

theorem row (u : Computes s (fun x => Serial.code (l x))) :
    Axis s (r:=fun x => sourceRadius (wire (I x))) (fun x => (board (I x)).row (l x)) :=
  Axis.station (w:=fun _ => 1) (j:=fun x => (ShellScale.Schedule.build (I x)).rowNum (l x))
    (fun x => (explicit_scale (I x)).left) false (by intro; norm_num)
    (fun _ => place_pos _ _) (fun _ => place_le _ _) h.width.sourceRadius (fun _ => radial_spec _)
    (by intro; norm_num [SaddleMount.Strip.Source.Station.sign])
    ((addressBook h).rowNum (fun x => ShellScale.Schedule.ranking (I x)) (l:=l) u)

theorem col (v : Computes s (fun x => Serial.code (k x))) :
    Axis s (r:=fun x => sourceRadius (wire (I x))) (fun x => (board (I x)).col (k x)) :=
  Axis.station (w:=fun _ => -1) (j:=fun x => (ShellScale.Schedule.build (I x)).colNum (k x))
    (fun x => (explicit_scale (I x)).right) true (by intro; norm_num)
    (fun _ => place_pos _ _) (fun _ => place_le _ _) h.width.sourceRadius (fun _ => radial_spec _)
    (by intro; norm_num [SaddleMount.Strip.Source.Station.sign])
    ((addressBook h).colNum (fun x => ShellScale.Schedule.ranking (I x)) (k:=k) v)

#print axioms row
#print axioms col
end Start
end PairedInteger.Strip
end
