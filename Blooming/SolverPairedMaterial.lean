import SolverPairedKeys
import SolverPairedSupports

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity SaddleShell SaddleShell.DividerMotion
open FiniteDrawing.Compile.Serial (Computes)
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 512

namespace Key
variable {μ t : ℝ} {A : Plate μ t} {l : A.Face}
  (K : Key l) (C : Corners A.K μ)

def swinging : {l : A.Face} → Key l → Bool
  | _,.front _ => false
  | _,.back _ => false
  | _,.strip j _ _ _ => decide (A.fixed ≠ some j)

theorem mode : (K.material C).mode = if K.swinging then some K.edge else none := by
  have h := K.on C
  cases K with
  | front j => exact h.1
  | back j => exact h.1
  | strip j _ _ _ =>
    rcases h.2 with ⟨e,g⟩|⟨e,g⟩ <;> simp [swinging,edge,e,g]

theorem local_open : (K.material C).localAt 0 =
    if K.swinging then pose (A.K K.edge) t 0 (K.pos C) else SaddleShell.placed t (K.pos C) := by
  rw [Plate.Mark.localAt,K.position,K.mode]
  split <;> rfl

theorem rear_flag : (K.material C).rear = (!K.swinging && K.high) := by
  have z : (K.pos C).2.2 = bit K.high := rfl
  rw [Plate.Mark.rear,Plate.Mark.height,K.local_open]
  cases e : K.swinging <;> cases b : K.high <;>
    simp [pose,SaddleShell.placed,z,b,bit,A.thick.ne]

theorem ordinary : (K.material C).ordinary := by
  have z : (K.pos C).2.2 = bit K.high := rfl
  rw [Plate.Mark.ordinary,Plate.Mark.height,K.local_open]
  cases K.swinging <;> cases b : K.high <;> simp [pose,SaddleShell.placed,z,b,bit]

end Key

variable {Ω : Type} {s : Ω → Word} {t : Ω → ℝ}
  {P : Ω → Point} {L : Ω → Side} {b : Ω → Bool}

theorem bit_read (h : Computes s (fun x => [b x])) :
    Scalar s (fun x => bit (b x)) :=
  (Scalar.choose h (Scalar.one s) (Scalar.zero s)).change
    fun x => by cases b x <;> simp [List.headD,bit]

theorem placed_read (h : Scalar s t) (v : Spatial s P) :
    Spatial s (fun x => SaddleShell.placed (t x) (P x)) :=
  ⟨v.fst,v.snd,v.thd.mul h⟩

theorem pose_read (h : Scalar s t) (v : Spatial s P) (l : SideData s L) :
    Spatial s (fun x => pose (L x) (t x) 0 (P x)) := by
  have d := ((l.shift.pow 2).add ((h.pow 2).mul
    ((Scalar.one s).sub ((Scalar.zero s).pow 2)))).sqrt.sub l.shift
  have w := v.thd.mul d
  exact ⟨v.fst.add (w.mul l.a),v.snd.add (w.mul l.b),(v.thd.mul (Scalar.zero s)).mul h⟩

theorem if_point {Q : Ω → Point} (h : Computes s (fun x => [b x]))
    (v : Spatial s P) (u : Spatial s Q) :
    Spatial s (fun x => if b x then P x else Q x) := by
  constructor
  · exact (Scalar.choose h v.fst u.fst).change
      fun x => by cases e : b x <;> simp [List.headD,e]
  · exact (Scalar.choose h v.snd u.snd).change
      fun x => by cases e : b x <;> simp [List.headD,e]
  · exact (Scalar.choose h v.thd u.thd).change
      fun x => by cases e : b x <;> simp [List.headD,e]

#print axioms Key.local_open
#print axioms Key.ordinary
#print axioms Key.rear_flag
#print axioms pose_read
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
