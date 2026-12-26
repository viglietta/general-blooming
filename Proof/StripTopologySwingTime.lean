import StripSwingFile
noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.Strip.Source (explicit_scale)
open SaddleShell.DividerMotion
open scoped Classical
set_option maxHeartbeats 430000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m}
open Complexity
open FiniteDrawing.Compile.Serial (Computes)
open FiniteDrawing.Binary (pack)
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open SaddleMount.EffectivePlane (Plane)
variable {X : Type} {s : X → Word} {n : X → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    {i j : ∀ x, Tile (I x)} {v : ∀ x, Fin (sideCount (I x) (i x))}
    {k : X → ℕ} {P : ∀ x, Pattern (I x)} {H : ∀ x, (P x).Coating (k x)}

namespace Read
open SaddleMount.Strip (vertical chart U W tangent)
variable {a c : X → Plane} {y : X → Vec} {t z : X → ℚ} (f : PlaneQ s a) (g : PlaneQ s c)
    (p : VecQ s y)

include f in
theorem axes : VecQ s (fun x => U (a x)) ∧ VecQ s (fun x => W (a x)) :=
  ⟨(f.normal.sub (VecQ.const s vertical)).reflect (VecQ.const s (1,0,0)),
   (f.normal.sub (VecQ.const s vertical)).reflect (VecQ.const s (0,1,0))⟩

include f p in
theorem inward : VecQ s (fun x => Swing.inward (a x) (y x)) := by
  have r := (f.normal.sub (VecQ.const s vertical)).reflect p
  exact VecQ.mk r.x r.y (f.height.sub r.z)

include f p in
theorem outward : VecQ s (fun x => Swing.outward (a x) (y x)) :=
  (((axes f).1.smul p.x).add ((axes f).2.smul p.y)).add
    (f.normal.smul (f.height.sub p.z))

include f g in
theorem contact : PlaneQ s (fun x => tangent (a x) (c x)) := by
  have d := (g.normal.distSq f.normal).inv
  have r := Q.const s (1/2)
  exact PlaneQ.mk (((g.normal.sub f.normal).smul d).add (f.normal.smul r))
    ((d.mul (g.height.sub f.height)).add (r.mul f.height))

include f g in
theorem params : VecQ s (fun x => Swing.parameters (a x) (c x)) :=
  VecQ.mk ((axes f).1.dot (contact f g).normal) ((axes f).2.dot (contact f g).normal)
    (contact f g).height

include f g in
theorem length : Q s (fun x => Swing.size (a x) (c x)) :=
  (contact f g).normal.dot (contact f g).normal

include f g p in
theorem slide (h : Q s t) (e : Q s z) :
    VecQ s (fun x => Swing.slide (a x) (c x) (t x) (z x) (y x)) := by
  have v := inward f p
  have u := params f g
  have d := (e.mul h).div ((Q.const s 2).mul (length f g))
  exact outward f (VecQ.mk (v.x.add (d.mul u.x)) (v.y.add (d.mul u.y)) (Q.const s 0))

include f g p in
theorem turn (h : Q s t) : VecQ s (fun x => Swing.turnBack (a x) (c x) (t x) (y x)) := by
  have u := params f g
  have w := ((u.x.mul p.x).add (u.y.mul p.y)).sub u.z
  have d := (Q.const s 2).mul (h.sub (w.div (length f g)))
  exact VecQ.mk (p.x.add (d.mul u.x)) (p.y.add (d.mul u.y)) (Q.const s 0)

#print axioms slide
#print axioms turn
end Read
end PairedInteger.Strip.Topology
end
