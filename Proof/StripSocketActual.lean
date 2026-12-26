import StripSocketArm
import StripSocketProgram

noncomputable section
namespace PairedInteger.Strip
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.EffectivePlane (Plane)
open SaddleMount.Strip.Source
open SaddleMount.Strip.Source.Station (base)
open Socket Complexity FreeNet.Distributed.Twelve.ShellScale.Code
open scoped Classical
set_option maxHeartbeats 300000
set_option synthInstance.maxSize 512

namespace Socket

def turn {m : ℕ} : DividerTree.Support m → Bool
  | none => false
  | some (d,_) => d

def depth {m : ℕ} : DividerTree.Support m → ℕ
  | none => 0
  | some (_,i) => i.val+1

theorem depth_bound {m : ℕ} (t : DividerTree.Support m) : depth t ≤ m := by
  obtain _|⟨d,i⟩ := t
  · exact Nat.zero_le _
  · exact i.isLt

end Socket

variable {m : ℕ} (J : SingleCut.Instance m)

def series (j : ℕ) (d : Bool) (i : Fin (groups J)) :=
  SaddleMount.Strip.Source.Order.pins (radial (wire J)) d (accuracy J j)
    (FreeNet.Distributed.Twelve.size J) i

theorem length_bits (j : ℕ) : groups J ≤ accuracy J j ∧ 3 ≤ accuracy J j := by
  have h := (station_count J).2.2
  unfold accuracy shellBits sourceBits
  unfold stations stages at *
  omega

theorem series_arm (j : ℕ) (d : Bool) :
    Arm (groups J) (accuracy J j) (rootPlane (datum J) (accuracy J j)) (series J j d) := by
  have z := components J j
  have g := length_bits J j
  refine ⟨z.1.1,fun i => ?_,fun i => ?_,fun i => pin_bound _ _ _ _,?_,g.2⟩
  · cases d
    · exact (z.2.1.2.1.2.1 i).1
    · exact (z.2.2.1.2.1.2.1 i).1
  · cases d
    · exact (z.2.1.2.1.2.1 i).2.1
    · exact (z.2.2.1.2.1.2.1 i).2.1
  · exact_mod_cast g.1.trans (Nat.lt_two_pow_self (n:=accuracy J j)).le

def joined (j : ℕ) (t : DividerTree.Support (groups J)) (z : Bracket) : Prop :=
  let P := series J j (turn t)
  let k := accuracy J j
  Built P k (depth t) j (depth_bound t) z.a z.b z.before z.p (z.x-z.p) ∧
    Built P k (depth t) j (depth_bound t) z.a z.b z.after z.q (z.y-z.q)

theorem series_bound (b : Blade J) (j : ℕ) :
    j+4*allowance (socket J b)+5 ≤ accuracy J j := by
  have h : (allowanceWord J b).length ≤ countAll J := table_cap (allowanceWord J) (Serial.total b)
  rw [allowanceWord,Bridge.Emit.ones_length] at h
  unfold accuracy shellBits extra sourceBits
  omega

theorem series_joined (j : ℕ) (b : Blade J) :
    joined J j ((build J).D.mount b) (socket J b) := by
  let t := (build J).D.mount b
  have h := series_bound J b j
  have v := (socket_spec J b).1.target
  have r := series_arm J j (turn t)
  exact ⟨r.build (depth_bound t) v.1 (Nat.le_add_right _ _) h,
         r.build (depth_bound t) v.2 (Nat.le_add_left _ _) h⟩

#print axioms series_joined
end PairedInteger.Strip
end
