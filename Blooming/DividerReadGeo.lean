import DividerReadAxis
import DividerDevice
import DividerSpineDisk
noncomputable section
namespace FreeNet.Distributed.Twelve.Hinge
open SaddleKin SaddleMount SaddleMount.DividerPose DividerTree DividerSpine
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ}
  (Z : Scheme I) (S : Scale I r D)

abbrev Index (I : SingleCut.Instance n) := Fin (groups I)

def spindle (l : Blade I) : Axis where
  d := (Front.rig Z S).dir l
  o := Sum.elim (Front.rig Z S).pinL (Front.rig Z S).pinR l
  K := r^10
  pos := by
    rcases l with l|k
    · exact one_pos.trans_le (Front.soundL Z S l).norm.1
    · exact one_pos.trans_le (Front.soundR Z S k).norm.1
  perp := by
    rcases l with l|k <;>
      simp only [FreeNet.Layout.dir,Front.rig,leftD,rightD,qDir,dot] <;> ring

def axisL (i : Index I) : Axis where
  d := ((rest I).pL Z S i).d
  o := ((rest I).pL Z S i).o
  K := r^10
  pos := (Lever.unit r _ _ 0 1).1.symm ▸ zero_lt_one
  perp := by simp only [Angles.pL,Lever.pivotL,qDir,dot,sm]; ring

def axisR (i : Index I) : Axis where
  d := ((rest I).pR Z S i).d
  o := ((rest I).pR Z S i).o
  K := r^10
  pos := (Lever.unit r _ _ 0 1).2.symm ▸ zero_lt_one
  perp := by simp only [Angles.pR,Lever.pivotR,qDir,dot,sm]; ring

def pivot (s : Bool) (i : Index I) : Axis := if s then axisR Z S i else axisL Z S i

theorem normalized (s : Bool) (i : Index I) : sq (pivot Z S s i).d = 1 := by
  cases s
  · exact (Lever.unit r _ 0 0 1).1
  · exact (Lever.unit r _ 0 0 1).2

def mark (s : Bool) (i : Index I) := 2*i.val+s.toNat
theorem mark_lt (s : Bool) (i : Index I) : mark s i < 2*groups I := by
  cases s <;> simp [mark]
  omega

def asSpin (a : Angles I) (s : Bool) (i : Index I) : Spin := (a.sn (mark s i),1-a.cs (mark s i))
theorem valid_spin (a : Angles I) (s : Bool) (i : Index I) :
    Spin.valid (pivot Z S s i).d (asSpin a s i) := by
  unfold Spin.valid
  rw [normalized]
  dsimp only [asSpin]
  linarith only [a.circle (mark s i)]

def material : Blade I → SaddlePolygon.Point → V := Sum.elim
  (fun l x => (Front.rig Z S).ptL l x.1 x.2) (fun k x => (Front.rig Z S).ptR k x.1 x.2)

def mounted (a : Angles I) (p : Support (groups I)) (x : V) :=
  match p with
  | none => x
  | some (false,i) => path (a.L Z S) (2*i.val+1) x
  | some (true,i) => path (a.R Z S) (2*i.val+2) x

theorem idle (P : V) : Angles.idle.move P = P := by
  ext <;> simp [Angles.idle,Pivot.move,transform,add,sub,sm]

theorem assemble (a : Angles I) (s : Bool) (i : Index I) (x : V) :
    mounted Z S a (some (s,i)) x =
      mounted Z S a (before s i) (turnAt (pivot Z S s i).d (asSpin a s i) (pivot Z S s i).o x) := by
  cases s
  · change path (a.L Z S) (2*i.val+1) x = mounted Z S a _ ((a.pL Z S i).move x)
    rw [path,a.left]
    unfold before
    split
    · rename_i h
      rw [h]
      rfl
    · rename_i h
      let j : Index I := ⟨i.val-1,by omega⟩
      change _ = path _ (2*j.val+1) _
      have e : 2*i.val = 2*j.val+1+1 := by dsimp [j]; omega
      rw [e,path,Angles.L,dite_eq_right (by omega),idle]
  · change path (a.R Z S) (2*i.val+2) x = mounted Z S a _ ((a.pR Z S i).move x)
    rw [path,a.right]
    rw [path]
    have skip : a.R Z S (2*i.val) = Angles.idle := by
      unfold Angles.R; rw [dite_eq_right (by omega)]
    rw [skip,idle]
    unfold before
    split
    · rename_i h
      rw [h]
      rfl
    · rename_i h
      let j : Index I := ⟨i.val-1,by omega⟩
      change _ = path _ (2*j.val+2) _
      rw [show 2*i.val = 2*j.val+2 by dsimp [j]; omega]

theorem tip (a : Angles I) (b : Spins I) (i : Blade I) (x : SaddlePolygon.Point) :
    Front.orbit Z S a b i x =
    coords (mounted Z S a (Z.D.mount i)
      (turnAt (spindle Z S i).d (b i) (spindle Z S i).o (material Z S i x))) := by
  rcases i with l|k
  · simp only [Front.orbit,Sum.elim_inl]
    rcases Z.D.left_chain l with h|⟨j,h⟩ <;> rw [h] <;> rfl
  · simp only [Front.orbit,Sum.elim_inr]
    rcases Z.D.right_chain k with h|⟨j,h⟩ <;> rw [h] <;> rfl

#print axioms assemble
#print axioms tip
end FreeNet.Distributed.Twelve.Hinge
