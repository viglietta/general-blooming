import ReadPlane

noncomputable section
namespace SaddleKin.Frame
open FreeNet Real
variable (F : Frame)
theorem entire (d : V) (h : d = sm (√(sq d)) F.z) (p : V) (b : Spin) :
    F.localize (turnAt d b F.origin p) =
      circleMap d b (F.localize p) := by
  have hx : dot F.x d = 0 := by rw [h,scalar,F.xz,mul_zero]
  have hy : dot F.y d = 0 := by rw [h,scalar,F.orth,mul_zero]
  have ex (q : V) : dot F.x (cross d q) = -√(sq d)*dot F.y q := by
    have a : cross d q = sm (√(sq d)) (cross F.z q) := by
      conv => lhs; rw [h]
      ext <;> simp only [cross,sm] <;> ring
    rw [a,scalar,x,vector_triple,F.orth,F.sz]
    ring
  have ey (q : V) : dot F.y (cross d q) = √(sq d)*dot F.x q := by
    conv => lhs; rw [h]
    simp only [x,dot,cross,sm]
    ring
  have comp (v : V) (hv : dot v d = 0) :
      dot v (sub (turnAt d b F.origin p) F.origin) =
      dot v (sub p F.origin)*(1-sq d*b.2) + dot v (cross d (sub p F.origin))*b.1 := by
    have tr (w : V) :
        dot v (cross d (cross d w)) = dot v d * dot d w - sq d * dot v w := by
      simp only [dot,cross,sq]
      ring
    have aux : dot v (sub (turnAt d b F.origin p) F.origin) =
        dot v (sub p F.origin) + dot v (cross d (sub p F.origin))*b.1 +
        dot v (cross d (cross d (sub p F.origin)))*b.2 := by
      unfold turnAt
      generalize sub p F.origin = w
      simp only [transform,sub,dot,sm,add]
      ring
    rw [aux,tr,hv]; ring
  have axis : dot F.z (sub (turnAt d b F.origin p) F.origin) = dot F.z (sub p F.origin) := by
    unfold turnAt transform
    conv => lhs; rw [h]
    simp only [sub,cross,add,dot,sm]
    ring
  simp only [localize,circleMap,comp _ hx,comp _ hy,axis,ex,ey,Prod.mk.injEq]
  refine ⟨?_,?_,trivial⟩ <;> ring

end SaddleKin.Frame

namespace FreeNet
open SaddleKin Real
variable {E V : Type} [Fintype E] [Fintype V]

theorem shift_pivot (i : Pin E V) (b : Spin) (p : SaddleKin.V) :
    turnAt ((rig E V).dir i) b (pivot i) p =
      turnAt ((rig E V).dir i) b (axisFrame i).origin p := by
  let d := (rig E V).dir i
  let q := (axisFrame i).origin
  have k : cross d (sub q (pivot i)) = ⟨0,0,0⟩ := by
    let M := 1/(rho E V)^3
    let K := (rho E V)^10
    let A := ((side i).mount (sc E V)).A (ix i)
    let I := ((side i).mount (sc E V)).I (ix i)
    let t := center (1/(rho E V)) (1/(rho E V)^40) (ix i)
    have eq : d = (side i).axis K A := by cases i <;> rfl
    rw [eq]
    change cross _ (sub ((side i).hinge M K I A t) ((side i).hinge M K I A 0)) = _
    cases side i <;> ext <;>
      simp only [Side.axis,Side.hinge,leftD,rightD,leftH,rightH,cross,line,sub] <;> ring
  have w : cross d (sub p (pivot i)) = cross d (sub p q) := by
    rw [show cross d (sub p (pivot i)) = add (cross d (sub p q)) (cross d (sub q (pivot i))) by
      ext <;> simp only [add,cross,sub] <;> ring,k]
    ext <;> simp [add]
  change turnAt d b (pivot i) p = turnAt d b q p
  unfold turnAt transform
  rw [w]
  ext <;> simp only [add,sub] <;> ring

theorem axis_pos (i : Pin E V) : 0 < sq ((rig E V).dir i) := by
  have eq : (rig E V).dir i = (side i).Dvec (sc E V) (ix i) := by cases i <;> rfl
  rw [eq]
  exact zero_lt_one.trans_le ((side i).norm_axis (sc E V) (range i).1 (range i).2).1

theorem whole_frame (i : Pin E V) (b : Angles E V) (y z : ℝ) :
    let H := (axisFrame i).basis
    H (coords (moved b i y z)) =
      circleMap ((rig E V).dir i) (b i) (H (coords (original i y z))) := by
  intro H
  rw [placed,shift_pivot]
  have eq : (rig E V).dir i = (side i).Dvec (sc E V) (ix i) := by cases i <;> rfl
  have k : (axisFrame i).z = normalized ((rig E V).dir i) := by rw [eq];rfl
  exact (axisFrame i).entire _ (by rw [k]; exact norm_times (axis_pos i)) _ _

#print axioms FreeNet.whole_frame
end FreeNet
