import EffectivePlaneShell

namespace SaddleMount.TrianglePair
open ExplicitNormal EffectivePlane

def Seed (p q n : V) : Prop := dot n n = 1 ∧ dot p n = dot q n

def Face (p q r n : V) : Prop := Seed p q n ∧ Seed p r n

theorem seed_plane {p q n : V} (h : Seed p q n) (x : V) :
    dot (pencil n p q x).1 (pencil n p q x).1 = 1 ∧
    dot p (pencil n p q x).1 = (pencil n p q x).2 ∧
    dot q (pencil n p q x).1 = (pencil n p q x).2 := by
  by_cases z : q = p
  · subst q
    exact ⟨snap_unit h.1 _,rfl,rfl⟩
  exact seam h.1 z h.2 x

theorem join {p q n x r : V} (h : Seed p q n)
    (i : dot r (pencil n p q x).1 = (pencil n p q x).2) :
    Face p q r (pencil n p q x).1 := by
  obtain ⟨a,b,c⟩ := seed_plane h x
  exact ⟨⟨a,b.trans c.symm⟩,⟨a,b.trans i.symm⟩⟩

theorem Face.last {p q r n : V} (h : Face p q r n) : Seed q r n :=
  ⟨h.1.1,h.1.2.symm.trans h.2.2⟩

structure Boundary where
  a : V
  b : V
  c : V
  d : V
  ab : V
  ac : V
  bd : V
  cd : V

structure Boundary.Valid (s : Boundary) : Prop where
  front : Seed s.a s.b s.ab
  left : Seed s.a s.c s.ac
  right : Seed s.b s.d s.bd
  back : Seed s.c s.d s.cd

structure Request where
  f : V
  l : V
  r : V
  g : V
  u : V
  v : V

structure Triple where
  base : Plane
  left : Plane
  right : Plane

def Triple.good (t : Triple) := det t.base t.left t.right ≠ 0

def Triple.point (t : Triple) := meet t.base t.left t.right

theorem Triple.hits {t : Triple} (h : t.good) :
    dot t.point t.base.1 = t.base.2 ∧ dot t.point t.left.1 = t.left.2 ∧
    dot t.point t.right.1 = t.right.2 := incidence h

variable (s : Boundary) (z : Request)

def front : Triple :=
  ⟨pencil s.ab s.a s.b z.f, pencil s.ac s.a s.c z.l, pencil s.bd s.b s.d z.r⟩

def back : Triple :=
  ⟨pencil s.cd s.c s.d z.g,
    pencil (front s z).left.1 s.c (front s z).point z.u,
    pencil (front s z).right.1 s.d (front s z).point z.v⟩

def childA : Boundary :=
  ⟨s.a, (front s z).point, s.c, (back s z).point,
    (front s z).base.1, s.ac, (back s z).left.1, (back s z).base.1⟩

def childB : Boundary :=
  ⟨s.b, (front s z).point, s.d, (back s z).point,
    (front s z).base.1, s.bd, (back s z).right.1, (back s z).base.1⟩

structure Certified : Prop where
  frontFace : Face s.a s.b (front s z).point (front s z).base.1
  backFace : Face s.c s.d (back s z).point (back s z).base.1
  nearA : Face s.a s.c (front s z).point (front s z).left.1
  farA : Face s.c (front s z).point (back s z).point (back s z).left.1
  nearB : Face s.b s.d (front s z).point (front s z).right.1
  farB : Face s.d (front s z).point (back s z).point (back s z).right.1
  nextA : (childA s z).Valid
  nextB : (childB s z).Valid

theorem advance (h : s.Valid) (f : (front s z).good) (b : (back s z).good) :
    Certified s z := by
  obtain ⟨fa,fb,fc⟩ := Triple.hits f
  obtain ⟨ba,bb,bc⟩ := Triple.hits b
  have i : Face s.a s.b (front s z).point (front s z).base.1 :=
    join (x:=z.f) h.front fa
  have j : Face s.a s.c (front s z).point (front s z).left.1 :=
    join (x:=z.l) h.left fb
  have k : Face s.b s.d (front s z).point (front s z).right.1 :=
    join (x:=z.r) h.right fc
  have p : Face s.c s.d (back s z).point (back s z).base.1 :=
    join (x:=z.g) h.back ba
  have q : Face s.c (front s z).point (back s z).point (back s z).left.1 :=
    join (x:=z.u) j.last bb
  have t : Face s.d (front s z).point (back s z).point (back s z).right.1 :=
    join (x:=z.v) k.last bc
  exact ⟨i,p,j,q,k,t,⟨i.2,h.left,q.last,p.2⟩,⟨i.last,h.right,t.last,p.last⟩⟩

theorem target_determinant (a b c d : V) :
    dot (cross a b) (cross (cross a c) (cross b d)) = vol a b c * vol a b d := by
  unfold cross dot vol
  ring

theorem target_independent {a b c d : V} (h : vol a b c ≠ 0) (k : vol a b d ≠ 0) :
    dot (cross a b) (cross (cross a c) (cross b d)) ≠ 0 := by
  rw [target_determinant]
  exact mul_ne_zero h k

theorem rear_independent {a b x : V} (h : vol a b x ≠ 0) :
    dot (cross a b) (cross (cross a x) (cross b x)) ≠ 0 :=
  target_independent h h

#print axioms advance
#print axioms target_independent
#print axioms rear_independent
end SaddleMount.TrianglePair
