import IntegerTrianglePair

namespace SaddleMount.TrianglePair
open ExplicitNormal EffectivePlane

def Boundary.Small (s : Boundary) (k : ℕ) :=
  Bound k s.a ∧ Bound k s.b ∧ Bound k s.c ∧ Bound k s.d ∧
  Bound k s.ab ∧ Bound k s.ac ∧ Bound k s.bd ∧ Bound k s.cd

def Request.Small (z : Request) (k : ℕ) :=
  Bound k z.f ∧ Bound k z.l ∧ Bound k z.r ∧
  Bound k z.g ∧ Bound k z.u ∧ Bound k z.v

def Triple.Small (t : Triple) (k : ℕ) :=
  planeBound k t.base ∧ planeBound k t.left ∧ planeBound k t.right

variable {k t : ℕ} {s : Boundary} {z : Request}

theorem Boundary.Small.mono (h : s.Small k) (l : k ≤ t) : s.Small t := by
  obtain ⟨a,b,c,d,e,f,g,j⟩ := h
  exact ⟨a.mono l,b.mono l,c.mono l,d.mono l,e.mono l,f.mono l,g.mono l,j.mono l⟩

theorem Request.Small.mono (h : z.Small k) (l : k ≤ t) : z.Small t := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  exact ⟨a.mono l,b.mono l,c.mono l,d.mono l,e.mono l,f.mono l⟩

def pcost (k : ℕ) := 2019*k+1418
def mcost (k : ℕ) := 30*pcost k+10

theorem small_pencil {x y n v : V} (a : Bound k x) (b : Bound k y) (c : Bound k n)
    (d : Bound k v) : planeBound (pcost k) (pencil n x y v) := by
  obtain ⟨u,w⟩ := pencil_height c a b d
  exact ⟨u.mono (by unfold pcost; omega),w⟩

theorem small_front (s0 : s.Small k) (z0 : z.Small k) :
    (front s z).Small (pcost k) := by
  obtain ⟨a,b,c,d,e,f,g,_⟩ := s0
  exact ⟨small_pencil a b e z0.1,small_pencil a c f z0.2.1,
    small_pencil b d g z0.2.2.1⟩

theorem small_point {q : Triple} (h : q.Small (pcost k)) :
    Bound (mcost k) q.point := meet_height h.1 h.2.1 h.2.2

theorem small_back (s0 : s.Small k) (z0 : z.Small k) :
    (back s z).Small (pcost (mcost k)) := by
  have f := small_front s0 z0
  have u : pcost k ≤ mcost k := by unfold mcost; omega
  have e : k ≤ mcost k := by unfold mcost pcost; omega
  obtain ⟨_,_,c,d,_,_,_,g⟩ := s0.mono e
  obtain ⟨_,_,_,i,j,h⟩ := z0.mono e
  exact ⟨small_pencil c d g i,
    small_pencil c (small_point f) (f.2.1.1.mono u) j,
    small_pencil d (small_point f) (f.2.2.1.mono u) h⟩

theorem child_bounds (s0 : s.Small k) (z0 : z.Small k) :
    (childA s z).Small (mcost (mcost k)) ∧ (childB s z).Small (mcost (mcost k)) := by
  have f := small_front s0 z0
  have b := small_back s0 z0
  have u : pcost (mcost k) ≤ mcost (mcost k) := by unfold mcost; omega
  have v : pcost k ≤ mcost (mcost k) := by unfold mcost pcost; omega
  have w : mcost k ≤ mcost (mcost k) := by unfold mcost pcost; omega
  have e : k ≤ mcost (mcost k) := by unfold mcost pcost; omega
  obtain ⟨a1,b1,c1,d1,_,m,n,_⟩ := s0.mono e
  have p := (small_point f).mono w
  have q := small_point b
  exact ⟨⟨a1,p,c1,q,f.1.1.mono v,m,b.2.1.1.mono u,b.1.1.mono u⟩,
    ⟨b1,p,d1,q,f.1.1.mono v,n,b.2.2.1.mono u,b.1.1.mono u⟩⟩

def trail : Boundary → List (Request × Bool) → Boundary
  | t, [] => t
  | t, (v,o)::l => trail (if o then childA t v else childB t v) l

theorem trail_bound (ts : List (Request × Bool)) (s0 : s.Small k)
    (h : ∀ t ∈ ts, t.1.Small k) :
    (trail s ts).Small ((2^ts.length)^32 * (k+1) - 1) := by
  induction ts generalizing k s with
  | nil => simpa [trail]
  | cons t ts ih =>
    obtain ⟨v,o⟩ := t
    have b := child_bounds s0 (h (v,o) (List.mem_cons_self ..))
    have a : (if o then childA s v else childB s v).Small (mcost (mcost k)) := by
      split
      · exact b.1
      · exact b.2
    have r (t) (e : t ∈ ts) : t.1.Small (mcost (mcost k)) :=
      (h t (List.mem_cons_of_mem _ e)).mono (by unfold mcost pcost; omega)
    rw [trail]
    apply (ih a r).mono
    apply Nat.sub_le_sub_right
    rw [List.length_cons,pow_succ (2:ℕ) ts.length,mul_pow,mul_assoc]
    apply Nat.mul_le_mul_left
    unfold mcost pcost
    norm_num
    omega

theorem short_trail {ts : List (Request × Bool)} {N : ℕ} (d : 2^ts.length ≤ N)
    (s0 : s.Small k) (h : ∀ t ∈ ts, t.1.Small k) :
    (trail s ts).Small (N^32 * (k+1)) := by
  apply (trail_bound ts s0 h).mono
  exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left d _))

#print axioms child_bounds
#print axioms short_trail
end SaddleMount.TrianglePair
