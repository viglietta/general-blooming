import StripSocketRear

noncomputable section
namespace PairedInteger.Strip
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.Strip.Source (explicit_scale)
open SaddleMount.EffectivePlane (lift R)
open scoped Classical
set_option maxHeartbeats 300000
set_option synthInstance.maxSize 512

open SaddleMount.ExplicitNormal (dot)
open SaddleMount.EffectivePlane (Plane)
open SaddleMount.Strip (value)

open SaddleMount.EffectivePlane (cross inner lift_dot)
open SaddleMount.EffectivePlane (det)
open SaddleMount.ExplicitNormal (dot_comm dot_sub dot_scale)
open SaddleMount.Strip (value)
open SaddleMount.Strip.Source (Z wire sourceRadius radial radial_spec)
open SaddleMount.Strip.Source.Station (supportRaw_eq)

open SaddleMount.Strip (Weld)
open SaddleMount.Strip.Source (rootPlane tangentPlane shellBits wire)
open SaddleMount.EffectivePlane (meet rear err step)
open Socket
open Complexity
open FiniteDrawing.Binary (pack)

def allowance (z : Bracket) :=
  budget z.a z.b z.before z.p (z.x-z.p) + budget z.a z.b z.after z.q (z.y-z.q)

theorem Bracket.Valid.target {z : Bracket} (h : z.Valid) :
    Target z.a z.b z.before z.p (z.x-z.p) ∧ Target z.a z.b z.after z.q (z.y-z.q) := by
  obtain ⟨p,q,_,_,x,_,_,u,w⟩ := h.entry_sign
  obtain ⟨y,_,_,t,e⟩ := h.exit_sign
  obtain ⟨f,g,i,j⟩ := h.endpoints
  exact ⟨⟨w,h.head,p,x,u,i,f⟩,⟨e,h.tail,q,y,t,j,g⟩⟩

def precise (k j : ℕ) (a b n : Plane) (p x : Vec) : Prop :=
  let A := rootPlane a k
  let B := rootPlane b k
  let N := tangentPlane A n k
  let C := entering a n k
  let D := leaving a b n x k
  Weld A B C D ∧ Aim A B N D x k ∧
    err (lift (meet A B C)) (lift p) ≤ step j^2 ∧
    err (lift (rear A B C (-(Socket.width k)^2))) (lift p) ≤ step j^2

theorem Socket.Target.precise {a b n : Plane} {p x : Vec} (u : Target a b n p x)
    {m k j : ℕ} (h : budget a b n p x ≤ m) (g : j+4*m+4 ≤ k) :
    PairedInteger.Strip.precise k j a b n p x := by
  obtain ⟨e,f,t⟩ := u.weld h (show j+4*m+3 ≤ k by omega)
  exact ⟨e,f,t,u.back h g⟩

def Precise (k j : ℕ) (z : Bracket) : Prop :=
  precise k j z.a z.b z.before z.p (z.x-z.p) ∧
  precise k j z.a z.b z.after z.q (z.y-z.q)

theorem Bracket.Valid.precise {z : Bracket} (h : z.Valid)
    {k j : ℕ} (g : j+4*allowance z+4 ≤ k) : Precise k j z :=
  ⟨h.target.1.precise (Nat.le_add_right _ _) g,h.target.2.precise (Nat.le_add_left _ _) g⟩

theorem table_cap {α : Type} {a : α} {l : List α} (c : α → Word) (h : a ∈ l) :
    (c a).length ≤ (pack c l).length := by
  induction l with
  | nil => contradiction
  | cons i l ih =>
    change _ ≤ (pairWords (c i) (pack c l)).length
    rw [pairWords_length]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    have := ih h
    omega

variable {m : ℕ} (J : SingleCut.Instance m)

def allowanceWord (b : Blade J) := Bridge.Emit.ones (allowance (socket J b))
def countAll := (pack (allowanceWord J) (Serial.list (Blade J))).length
def extra (j : ℕ) := j + 4*countAll J+4
def accuracy (j : ℕ) := shellBits (wire J) (extra J j)

theorem enough (b : Blade J) (j : ℕ) : j+4*allowance (socket J b)+4 ≤ accuracy J j := by
  have h : (allowanceWord J b).length ≤ countAll J := table_cap (allowanceWord J) (Serial.total b)
  rw [allowanceWord,Bridge.Emit.ones_length] at h
  unfold accuracy shellBits extra
  omega

theorem simultaneous (j : ℕ) (b : Blade J) :
    Precise (accuracy J j) j (socket J b) := (socket_spec J b).1.precise (enough J b j)

#print axioms simultaneous
end PairedInteger.Strip
end
