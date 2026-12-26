import StripSourceCrease

noncomputable section
namespace FreeNet.Distributed.DividerSpine.Chain
variable (C : Chain) {i j : ℕ}

theorem trace_room (hi : i < C.n) (y : ℝ)
    (gap : pitch i / 5 < C.speed j * y) (hj : j < C.n) :
    32*C.w^2 < y := by
  have p := (C.speed_bounds hj).1
  have m := mul_lt_mul_of_pos_right (C.speed_bounds hj).2 (sq_pos_of_pos C.width)
  have z : C.T*C.w^2 = C.w := by rw [sq,← mul_assoc,C.T_mul,one_mul]
  have q := C.narrow (show i+1 ≤ C.n from hi)
  rw [pitch_step] at q
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ C.speed j by linarith [C.T_pos])
  linarith only [gap,m,z,q]

theorem exit_spacing (h : i < j) (hj : j < C.n) :
    C.T*C.exit i + 32*C.w < C.T*C.exit j := by
  have hi := h.trans hj
  have gap := C.cut_separation h hj (C.exit_range hi).2.le
  have e := C.rim_difference hj (C.exit i)
  rw [C.exit_eq hi] at e
  have p : pitch i / 5 < C.speed j * (C.exit j-C.exit i) := by linarith only [gap,e]
  have z : C.T*C.w^2 = C.w := by rw [sq,← mul_assoc,C.T_mul,one_mul]
  linarith only [mul_lt_mul_of_pos_left (C.trace_room hi _ p hj) C.T_pos,z]

theorem terminal_spacing (hi : i < C.n) :
    C.T*C.exit i + 32*C.w < C.T*C.last := by
  have h := C.rim_difference hi C.last
  rw [C.rim_last] at h
  have g := C.trace_room hi _ ((C.terminal_gap hi).trans_eq h) hi
  have z : C.T*C.w^2 = C.w := by rw [sq,← mul_assoc,C.T_mul,one_mul]
  linarith only [mul_lt_mul_of_pos_left g C.T_pos,z]

end FreeNet.Distributed.DividerSpine.Chain

namespace SaddleMount.Strip.Source
open FreeNet.Distributed.DividerSpine EffectivePlane ExplicitNormal

variable {C : Chain} {s : ℝ} {k m : ℕ} {a n : Plane} {right : Bool} {A : Cuts C m}
  {bs : List Plane} {x y : R}

def station (right : Bool) (x : R) := if right then -x.1 else -x.2.1
def endpoint (k : ℕ) (ps : List Plane) (a n b : Plane) :=
  unfoldPoint ps a (lift (meet (last ps a) b (path ps a (fresh (parameter k) a n))))

theorem station_near (j : Fin m)
    (p : close (3*tolerance k) x (SaddleKin.coords (C.onto s (A.endPoint right j)))) :
    |station right x-C.T*C.exit (A.mark j)| ≤ 3*tolerance k := by
  change close _ x (mark s right A j (C.exit (A.mark j))) at p
  rw [mark_eq] at p
  cases right
  · have q := p.2.1
    rw [←abs_neg]; simpa [station,sub_eq_add_neg,add_comm] using q
  · have q := p.1
    rw [←abs_neg]; simpa [station,sub_eq_add_neg,add_comm] using q

theorem Seams.index (t : Seams s right A k bs a n)
    {ps qs : List Plane} {b : Plane} (e : bs = ps ++ b::qs) :
    ∃ j : Fin m, ps.length = j.val ∧
      |station right (endpoint k ps a n b) - C.T*C.exit (A.mark j)| ≤ 3*tolerance k := by
  obtain ⟨j,h,_,_,_,_,_,_,near,_⟩ := t ps b qs e
  exact ⟨j,h,station_near j near⟩

theorem Seams.ordered (t : Seams s right A k bs a n) (g : Ready s right A k)
    {ps qs us vs : List Plane} {b c : Plane}
    (e : bs = ps ++ b::qs) (f : bs = us ++ c::vs) (h : ps.length < us.length) :
    station right (endpoint k ps a n b) + 26*C.w < station right (endpoint k us a n c) := by
  obtain ⟨i,l,p⟩ := t.index e
  obtain ⟨j,u,q⟩ := t.index f
  have k := C.exit_spacing (A.sorted (show i < j by omega)) (A.within j)
  linarith only [k,(abs_le.mp p).2,(abs_le.mp q).1,tol_small g.2.2.1]

theorem Seams.terminal (t : Seams s right A k bs a n) (g : Ready s right A k)
    {ps qs : List Plane} {b : Plane} (e : bs = ps ++ b::qs) :
    station right (endpoint k ps a n b) + 29*C.w < C.T*C.last := by
  obtain ⟨i,_,p⟩ := t.index e
  linarith only [C.terminal_spacing (A.within i),(abs_le.mp p).2,tol_small g.2.2.1]

#print axioms Seams.ordered
#print axioms Seams.terminal
end SaddleMount.Strip.Source
end
