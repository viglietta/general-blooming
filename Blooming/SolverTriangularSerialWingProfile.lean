import SolverWingTable
import SolverTriangularSerialBands
import SolverShellShiftFlags

noncomputable section
namespace TriangleTree.Comparisons.Wing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge.Emit
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512

open TriangleTree.Crossing SaddleMount
open Serial (Reads)
variable {Ω : Type} {s : Ω → Word}

structure ProfileData (s : Ω → Word) (p : Ω → Profile) : Prop where
  low : Scalar s (fun x => (p x).low)
  high : Scalar s (fun x => (p x).high)
  base : Scalar s (fun x => (p x).base)
  slope : Scalar s (fun x => (p x).slope)

namespace ProfileData
variable {f g : Ω → Profile}

theorem change (h : ProfileData s f) (e : ∀ x, f x = g x) : ProfileData s g :=
  (funext e) ▸ h

theorem branch {P : Ω → Prop} [DecidablePred P] (h : Flag s P)
    (a : ProfileData s f) (b : ProfileData s g) :
    ProfileData s (fun x => if P x then f x else g x) := by
  constructor
  · exact (Scalar.branch h.run a.low b.low).change fun x => by split <;> rfl
  · exact (Scalar.branch h.run a.high b.high).change fun x => by split <;> rfl
  · exact (Scalar.branch h.run a.base b.base).change fun x => by split <;> rfl
  · exact (Scalar.branch h.run a.slope b.slope).change fun x => by split <;> rfl

theorem uniform {b : Ω → Band} {c : Ω → ℝ}
    (l : Scalar s (fun x => (b x).lo)) (r : Scalar s (fun x => (b x).hi))
    (d : Scalar s c) : ProfileData s (fun x => Profile.uniform (b x) (c x)) :=
  let w := (Scalar.one s).div (Scalar.numeral s 32)
  ⟨l.sub w,r.add w,d,Scalar.zero s⟩

theorem wide {d : Ω → ℝ} (h : Scalar s d) : ProfileData s (fun x => Profile.wide (d x)) :=
  uniform (b:=fun _ => full) (Scalar.numeral s 4).neg (Scalar.numeral s 4) h

theorem tilt (s : Ω → Word) (t : Bool) : ProfileData s (fun _ => Profile.tilt t) := by
  have u := Scalar.numeral s 4
  have z := (Scalar.one s).div (Scalar.numeral s 32)
  refine ⟨u.neg.sub z,u.add z,(Scalar.numeral s 63).div (Scalar.numeral s 64),?_⟩
  cases t
  · exact ((Scalar.one s).div u).neg
  · exact (Scalar.one s).div u

theorem band {a b : Ω → Band} (p : Reads s a) (q : Reads s b)
    (l : Scalar s (fun x => (a x).lo)) (r : Scalar s (fun x => (a x).hi)) :
    ProfileData s (fun x => Profile.band (a x) (b x)) := by
  have w : Flag s (fun x => b x = full) := q (fun z => [@decide (z = full) (Classical.propDecidable _)])
  have u : Flag s (fun x => a x = top) :=
    p (fun z => [@decide (z = top) (Classical.propDecidable _)])
  have v : Flag s (fun x => a x = bot) :=
    p (fun z => [@decide (z = bot) (Classical.propDecidable _)])
  have c := ((Scalar.numeral s 3).div (Scalar.numeral s 128)).neg
  exact branch (w.both u) (tilt s false)
    (branch (w.both v) (tilt s true) (uniform (b:=a) l r c))

#print axioms band
end ProfileData

end TriangleTree.Comparisons.Wing
