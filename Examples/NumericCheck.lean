import Std

namespace SmallLock.Numeric

abbrev Z := Int × Int × Int

def hor (p q : Z) : Int := (p.1-q.1)^2 + (p.2.1-q.2.1)^2
def dist (p q : Z) : Int := hor p q + (p.2.2-q.2.2)^2

def off (o u b : Z) : Int :=
  (25000000*(u.1-b.1)-(u.1-o.1))^2 +
  (25000000*(u.2.1-b.2.1)-(u.2.1-o.2.1))^2 +
  (25000000*(u.2.2-b.2.2)-(u.2.2-o.2.2))^2

def dot (x y p : Z) : Int :=
  (y.1-x.1)*(p.1-x.1) + (y.2.1-x.2.1)*(p.2.1-x.2.1)

def det (x y p : Z) : Int :=
  (y.1-x.1)*(p.2.1-x.2.1) - (y.2.1-x.2.1)*(p.1-x.1)

def Side (d : Int) (o m u b l : Z) : Prop :=
  -10000000001*d < 100000*o.2.2 ∧ 100000*o.2.2 < -9999999999*d ∧
  hor o m < 6*d^2 ∧ 1503*d^2 < 1000*dist m u ∧ 100*dist m u < 169*d^2 ∧
  10000000390*d^2 < dist o u ∧ dist o u < 10000000410*d^2 ∧
  off o u b < 625*d^2 ∧ 1000*dist u l < 1231*d^2 ∧
  8092*d^2 < 1000000*(dist u l + dist b u - dist b l)

instance (d : Int) (o m u b l : Z) : Decidable (Side d o m u b l) := by
  unfold Side
  infer_instance

def Ordered (r s x y a e : Z) : Prop :=
  det x y e < det x y r ∧ det x y a < det x y e ∧ det x y s < det x y a ∧
  dot x y r < dot x y a ∧ dot x y e < dot x y s ∧
  (dot x y s - dot x y r)*(det x y r - det x y a) <
    (det x y r - det x y s)*(dot x y a - dot x y r) ∧
  (det x y r - det x y s)*(dot x y e - dot x y r) <
    (dot x y s - dot x y r)*(det x y r - det x y e)

instance (r s x y a e : Z) : Decidable (Ordered r s x y a e) := by
  unfold Ordered
  infer_instance

def Mix (p q r : Z) (n d : Int) : Prop :=
  0 < n ∧ n < d ∧
  d*r.1 = (d-n)*p.1 + n*q.1 ∧
  d*r.2.1 = (d-n)*p.2.1 + n*q.2.1 ∧
  d*r.2.2 = (d-n)*p.2.2 + n*q.2.2

instance (p q r : Z) (n d : Int) : Decidable (Mix p q r n d) := by
  unfold Mix
  infer_instance

def Certificate (d : Int) (o p q u b l v c k r s x y a e : Z) : Prop :=
  Mix o p r (-d-o.2.2) (p.2.2-o.2.2) ∧
  Mix o q s (-d-o.2.2) (q.2.2-o.2.2) ∧
  Mix u b x u.2.2 (u.2.2-b.2.2) ∧
  Mix v c y v.2.2 (v.2.2-c.2.2) ∧
  Mix x l a d (-l.2.2) ∧ Mix y k e d (-k.2.2) ∧
  r.2.2 = -d ∧ s.2.2 = -d ∧
  (dist s r + dist o r - dist s o)^2 < 4*dist s r*dist o r ∧
  199^2*d^2 < 100^2*hor r s ∧
  Side d o r u b l ∧ Side d o s v c k ∧ Ordered r s x y a e

instance (d : Int) (o p q u b l v c k r s x y a e : Z) :
    Decidable (Certificate d o p q u b l v c k r s x y a e) := by
  unfold Certificate
  infer_instance

def expand (h : Int) (p : Z) : Z := (h*p.1,h*p.2.1,h*p.2.2)

def mark (p q : Z) (n d : Int) : Z :=
  (((d-n)*p.1 + n*q.1)/d,
   ((d-n)*p.2.1 + n*q.2.1)/d,
   ((d-n)*p.2.2 + n*q.2.2)/d)

def multiplier (o p q u b l v c k : Z) : Int :=
  (p.2.2-o.2.2)*(q.2.2-o.2.2)*(u.2.2-b.2.2)*(v.2.2-c.2.2)*(-l.2.2)*(-k.2.2)

def Test (d : Int) (o p q u b l v c k : Z) : Prop :=
  let h := multiplier o p q u b l v c k
  let r := mark (expand h o) (expand h p) (-d-o.2.2) (p.2.2-o.2.2)
  let s := mark (expand h o) (expand h q) (-d-o.2.2) (q.2.2-o.2.2)
  let x := mark (expand h u) (expand h b) u.2.2 (u.2.2-b.2.2)
  let y := mark (expand h v) (expand h c) v.2.2 (v.2.2-c.2.2)
  let a := mark x (expand h l) d (-l.2.2)
  let e := mark y (expand h k) d (-k.2.2)
  0 < d ∧ 0 < h ∧ Certificate (h*d) (expand h o) (expand h p) (expand h q)
    (expand h u) (expand h b) (expand h l) (expand h v) (expand h c) (expand h k)
    r s x y a e

instance (d : Int) (o p q u b l v c k : Z) : Decidable (Test d o p q u b l v c k) := by
  unfold Test
  infer_instance

end SmallLock.Numeric

