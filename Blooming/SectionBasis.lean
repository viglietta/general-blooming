import Spare
import ShellAxes

noncomputable section
namespace SaddleKin

structure Frame where
  origin : V
  y : V
  z : V
  sy : sq y = 1
  sz : sq z = 1
  orth : dot y z = 0

namespace Frame
abbrev Pt := SaddleShell.Point
def xyz (p : Pt) : V := ⟨p.1,p.2.1,p.2.2⟩
variable (F : Frame)

def x := cross F.y F.z
def localize (p : V) : Pt :=
  (dot F.x (sub p F.origin),dot F.y (sub p F.origin),dot F.z (sub p F.origin))

def globalize (p : Pt) : V :=
  add F.origin (add (sm p.1 F.x) (add (sm p.2.1 F.y) (sm p.2.2 F.z)))

theorem cross_length (a b : V) :
    sq (cross a b) = sq a * sq b - dot a b ^ 2 := by
  unfold sq cross dot
  ring

theorem sx : sq F.x = 1 := by
  simp [x,cross_length,F.sy,F.sz,F.orth]

theorem xy : dot F.x F.y = 0 := by unfold x cross dot; ring
theorem xz : dot F.x F.z = 0 := by unfold x cross dot; ring
theorem flip (a b : V) : dot a b = dot b a := by unfold dot; ring

theorem component (p : Pt) (a : V) :
    dot a (sub (F.globalize p) F.origin) =
      p.1*dot a F.x + p.2.1*dot a F.y + p.2.2*dot a F.z := by
  simp only [globalize,add,sub,sm,dot]
  ring

theorem round_trip (p : Pt) : F.localize (F.globalize p) = p := by
  have h1 : dot F.x F.x = 1 := F.sx
  have h2 : dot F.y F.y = 1 := F.sy
  have h3 : dot F.z F.z = 1 := F.sz
  simp [localize,component,h1,h2,h3,F.xy,F.xz,F.orth,flip F.y F.x,
    flip F.z F.x,flip F.z F.y]

theorem norm_id (a b v : V) :
    (dot (cross a b) v)^2 + sq b*(dot a v)^2 + sq a*(dot b v)^2 =
      (sq a*sq b-(dot a b)^2)*sq v + 2*dot a b*dot a v*dot b v := by
  simp only [sq,dot,cross]
  ring

theorem lengths (p q : V) :
    SaddleShell.sqDist (F.localize p) (F.localize q) = sq (sub p q) := by
  have h := norm_id F.y F.z (sub p q)
  rw [F.sy,F.sz,F.orth] at h
  have c (v : V) : dot v (sub p F.origin)-dot v (sub q F.origin) = dot v (sub p q) := by
    simp only [dot,sub]
    ring
  simp only [SaddleShell.sqDist,localize,c,x]
  linarith

theorem inj : Function.Injective F.localize := by
  intro p q hp
  have eq := F.lengths p q
  rw [hp] at eq
  unfold SaddleShell.sqDist at eq
  simp only [sub_self,zero_pow (by decide : 2 ≠ 0),add_zero,sq,dot,sub] at eq
  ext <;> nlinarith [sq_nonneg (p.x-q.x),sq_nonneg (p.y-q.y),sq_nonneg (p.z-q.z)]

def basis : Pt ≃ₜ Pt where
  toFun p := F.localize (xyz p)
  invFun p := coords (F.globalize p)
  left_inv p := congrArg coords (F.inj (F.round_trip (F.localize (xyz p))))
  right_inv := F.round_trip
  continuous_toFun := by
    simp only [xyz,localize,dot,sub]
    fun_prop
  continuous_invFun := by
    simp only [globalize,coords,add,sm]
    fun_prop

theorem rigid (p q : Pt) :
    SaddleShell.sqDist (F.basis p) (F.basis q) = SaddleShell.sqDist p q := by
  refine (F.lengths (xyz p) (xyz q)).trans ?_
  simp only [xyz,sub,sq,dot,SaddleShell.sqDist,pow_two]

end Frame
end SaddleKin
