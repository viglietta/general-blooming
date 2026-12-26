import DevelopShared

namespace SaddleMount.Develop
open ExplicitNormal EffectivePlane
structure Hinge where
  o : V
  a : V
  b : V

def Hinge.act (h : Hinge) := turn h.o h.a h.b
def Hinge.good (h : Hinge) := dot h.a h.a = 1 ∧ dot h.b h.b = 1 ∧ h.a+h.b ≠ 0
def Hinge.small (h : Hinge) (k : ℕ) := Bound k h.o ∧ Bound k h.a ∧ Bound k h.b
def applyPath : List Hinge → V → V
  | [],p => p
  | h::tail,p => applyPath tail (h.act p)
def place (o : V) (l : List Hinge) (p : V) := applyPath l p - o

variable {k m : ℕ} {p q o : V} {h : Hinge} {l : List Hinge}
theorem one_step (hs : h.small k) (hp : Shared m p) :
    Shared (m+(78*k+50)) (h.act p) := by
  have origin := start hs.1
  have input : Shared (m+3*k+1) (p-h.o) := by
    rw [sub_eq_add_neg]
    exact hp.add origin.neg
  have first := reflected input hs.2.1
  have second := reflected first (hs.2.1.sum hs.2.2)
  exact (origin.add second).mono (by omega)

theorem path_limit (hs : ∀ a ∈ l, Hinge.small a k) (hp : Shared m p) :
    Shared (m+l.length*(78*k+50)) (applyPath l p) := by
  induction l generalizing p m with
  | nil => simpa [applyPath]
  | cons h t ih =>
    have e := ih (fun a ha => hs a (List.mem_cons_of_mem _ ha)) (one_step (hs h (by simp)) hp)
    rw [applyPath,List.length_cons,Nat.succ_mul]
    exact e.mono (by omega)

def budget (k depth : ℕ) := 6*k+1+depth*(78*k+50)
theorem place_limit (hs : ∀ a ∈ l, Hinge.small a k) (hp : Bound k p)
    (ho : Bound k o) (length : l.length ≤ m) :
    Bound (budget k m) (place o l p) := by
  rw [place,sub_eq_add_neg]
  have e := (path_limit hs (start hp)).add (start ho).neg
  have le := Nat.mul_le_mul_right (78*k+50) length
  exact e.bound.mono (by unfold budget; omega)

def onPlane (f : Plane) (v : V) := dot v f.1 = f.2
def upright (o : V) : Plane := ((0,0,1),o.2.2)
inductive Route (o : V) : List Hinge → Plane → Prop
  | base : Route o [] (upright o)
  | via {l : List Hinge} {h : Hinge} {f g : Plane}
      (ok : h.good) (src : f.1 = h.a) (dst : g.1 = h.b)
      (atF : onPlane f h.o) (atG : onPlane g h.o) (tail : Route o l g) :
      Route o (h::l) f

variable {f : Plane}
theorem aligned (r : Route o l f) (hp : onPlane f p) : (place o l p).2.2 = 0 := by
  induction r generalizing p with
  | base =>
    simp [onPlane,upright,dot] at hp
    simp [place,applyPath,hp]
  | @via t h f g ok src dst atF atG tail ih =>
    apply ih (p:=h.act p)
    have z := turn_plane ok.1 ok.2.1 ok.2.2 h.o p
    rw [←src,←dst,dot_sub,dot_sub] at z
    rw [onPlane] at atF atG hp ⊢
    rw [atG,atF,hp,sub_self] at z
    rw [Hinge.act,←src,←dst]
    exact sub_eq_zero.mp z

theorem shared_edge {g : Plane} (src : f.1 = h.a) (dst : g.1 = h.b)
    (atF : onPlane f h.o) (atG : onPlane g h.o)
    (a : onPlane f p) (b : onPlane g p) (o : V) (l : List Hinge) :
    place o (h::l) p = place o l p := by
  have z : h.act p = p := by
    unfold Hinge.act turn
    rw [rotate_fixed,add_sub_cancel]
    · rw [←src,dot_sub,show dot p f.1 = _ from a,show dot h.o f.1 = _ from atF,sub_self]
    · rw [←dst,dot_sub,show dot p g.1 = _ from b,show dot h.o g.1 = _ from atG,sub_self]
  rw [place,applyPath,z]
  rfl

theorem isometry (r : Route o l f) (p q : V) :
    distSq (place o l p) (place o l q) = distSq p q := by
  induction r generalizing p q with
  | base => simp [place,applyPath,distSq]
  | @via t h f g ok _ _ _ _ _ ih =>
    exact (ih (h.act p) (h.act q)).trans (turn_dist (unit_ne ok.1) ok.2.2 _ _ _)
#print axioms place_limit
#print axioms aligned
#print axioms shared_edge
#print axioms isometry
end SaddleMount.Develop
