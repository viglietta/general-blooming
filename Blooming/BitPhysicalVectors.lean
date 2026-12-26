import BitPhysical

noncomputable section
namespace FreeNet.Physical
open SaddleKin BitGrid
open SaddlePolygon (Point)

def PairBits (t n : ℕ) (p : Point) := Enc t n p.1 ∧ Enc t n p.2
def Triple (t n : ℕ) (p : SaddleKin.V) := Enc t n p.x ∧ Enc t n p.y ∧ Enc t n p.z
def Spatial (t n : ℕ) (p : Frame.Pt) := Triple t n (Frame.xyz p)

variable {t m n : ℕ} {p q : SaddleKin.V} {x : ℝ}

theorem Triple.mono (h : Triple t m p) (le : m ≤ n) : Triple t n p :=
  ⟨h.1.mono le,h.2.1.mono le,h.2.2.mono le⟩

theorem PairBits.mono {p : Point} (h : PairBits t m p) (le : m ≤ n) : PairBits t n p :=
  ⟨h.1.mono le,h.2.mono le⟩

theorem Triple.lit (h : Vec m p) (le : m ≤ width t) : Triple t 0 p :=
  ⟨Enc.literal (h.1.mono le),Enc.literal (h.2.1.mono le),Enc.literal (h.2.2.mono le)⟩

theorem Triple.add (a : Triple t m p) (b : Triple t n q) :
    Triple t (max m n+1) (SaddleKin.add p q) :=
  ⟨a.1.add b.1,a.2.1.add b.2.1,a.2.2.add b.2.2⟩

theorem Triple.sub (a : Triple t m p) (b : Triple t n q) :
    Triple t (max m n+1) (SaddleKin.sub p q) :=
  ⟨a.1.sub b.1,a.2.1.sub b.2.1,a.2.2.sub b.2.2⟩

theorem Triple.sm (a : Triple t m p) (b : Enc t n x) :
    Triple t (max n m+1) (SaddleKin.sm x p) :=
  ⟨b.mul a.1,b.mul a.2.1,b.mul a.2.2⟩

theorem Triple.dot (a : Triple t m p) (b : Triple t n q) :
    Enc t (max m n+3) (SaddleKin.dot p q) :=
  (((a.1.mul b.1).add (a.2.1.mul b.2.1)).add (a.2.2.mul b.2.2)).mono (by omega)

theorem Triple.cross (a : Triple t m p) (b : Triple t n q) :
    Triple t (max m n+2) (SaddleKin.cross p q) :=
  ⟨((a.2.1.mul b.2.2).sub (a.2.2.mul b.2.1)).mono (by omega),
    ((a.2.2.mul b.1).sub (a.1.mul b.2.2)).mono (by omega),
    ((a.1.mul b.2.1).sub (a.2.1.mul b.1)).mono (by omega)⟩

theorem Triple.unit (a : Triple t m p) : Triple t (m+6) (normalized p) :=
  (a.sm ((Enc.one t).div (a.dot a).sqrt)).mono (by omega)

structure FrameBits (t : ℕ) (F : Frame) : Prop where
  origin : Triple t 0 F.origin
  axisX : Triple t 10 F.x
  axisY : Triple t 10 F.y
  axisZ : Triple t 10 F.z

namespace FrameBits
variable {F : Frame} (f : FrameBits t F)
include f

theorem read (a : Triple t 0 p) : Spatial t 13 (F.basis (coords p)) :=
  ⟨f.axisX.dot (a.sub f.origin),f.axisY.dot (a.sub f.origin),f.axisZ.dot (a.sub f.origin)⟩

theorem place {x : Frame.Pt} (a : Spatial t m x) : Spatial t (max m 10+4) (F.basis.symm x) :=
  (f.origin.add ((f.axisX.sm a.1).add ((f.axisY.sm a.2.1).add
    (f.axisZ.sm a.2.2)))).mono (by omega)

end FrameBits
#print axioms FreeNet.Physical.FrameBits.place
end FreeNet.Physical
