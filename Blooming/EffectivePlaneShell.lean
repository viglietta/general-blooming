import EffectivePlaneMeet

namespace SaddleMount.EffectivePlane
open ExplicitNormal FreeNet.BitGrid

def offset (a : Plane) (t : ℚ) : Plane := (a.1,a.2+t)

def rear (a b c : Plane) (t : ℚ) : V := meet (offset a t) (offset b t) c

def pass (a b c : Plane) (t : ℚ) (x : V) : Plane :=
  pencil c.1 (meet a b c) (rear a b c t) x

variable {a b c : Plane} {t : ℚ}

theorem rear_facts (h : det a b c ≠ 0) (ht : t ≠ 0) :
    rear a b c t ≠ meet a b c ∧ dot (meet a b c) c.1 = dot (rear a b c t) c.1 := by
  have start := incidence h
  have stop := incidence (a:=offset a t) (b:=offset b t) (c:=c) h
  refine ⟨fun e => ?_,start.2.2.trans stop.2.2.symm⟩
  have hx : dot (rear a b c t) a.1 = a.2 + t := stop.1
  rw [e,start.1] at hx
  exact ht (by linarith)

theorem pass_incident (h : det a b c ≠ 0) (ht : t ≠ 0) (hc : dot c.1 c.1 = 1)
    (x : V) :
    let d := pass a b c t x
    dot d.1 d.1 = 1 ∧ dot (meet a b c) d.1 = d.2 ∧ dot (rear a b c t) d.1 = d.2 :=
  seam hc (rear_facts h ht).1 (rear_facts h ht).2 x

theorem meet_eq (h : det a b c ≠ 0) {p : V} (ha : dot p a.1 = a.2)
    (hb : dot p b.1 = b.2) (hc : dot p c.1 = c.2) : meet a b c = p := by
  have e := unique_meet h (x:=lift p) (by rw [residual,lift_dot,ha,sub_self])
    (by rw [residual,lift_dot,hb,sub_self]) (by rw [residual,lift_dot,hc,sub_self])
  simpa [lift,Prod.ext_iff] using e.symm

theorem matched (h : det a b c ≠ 0) (ht : t ≠ 0) (hc : dot c.1 c.1 = 1)
    {x : V} (hd : det a b (pass a b c t x) ≠ 0) :
    meet a b (pass a b c t x) = meet a b c ∧
      rear a b (pass a b c t x) t = rear a b c t := by
  have start := incidence h
  have stop := incidence (a:=offset a t) (b:=offset b t) (c:=c) h
  have z := pass_incident h ht hc x
  exact ⟨meet_eq hd start.1 start.2.1 z.2.1,
    meet_eq (a:=offset a t) (b:=offset b t) (c:=pass a b c t x) hd stop.1 stop.2.1 z.2.2⟩

theorem offset_height {k : ℕ} (ha : planeBound k a) (ht : Height k t) :
    planeBound (2*k+1) (offset a t) := by
  refine ⟨ha.1.mono (by omega),?_⟩
  simp only [offset,Rat.cast_add]
  exact (ha.2.add ht).mono (by omega)

theorem planeBound.mono {i j : ℕ} (ha : planeBound i a) (h : i ≤ j) :
    planeBound j a := ⟨ha.1.mono h,ha.2.mono h⟩

theorem pass_height {k : ℕ} {x : V} (ha : planeBound k a) (hb : planeBound k b)
    (hc : planeBound k c) (ht : Height k t) (hx : Bound k x) :
    planeBound (121140*k+82178) (pass a b c t x) := by
  have p := meet_height ha hb hc
  have q := meet_height (offset_height ha ht) (offset_height hb ht) (hc.mono (by omega))
  have cost := pencil_height (b:=60*k+40) (hc.1.mono (by omega))
    (p.mono (by omega)) (q.mono (by omega)) (hx.mono (by omega))
  exact ⟨cost.1.mono (by omega),cost.2.mono (by omega)⟩

noncomputable section

theorem cauchy_all (x y : R) : inner x y ^ 2 ≤ len x * len y := by
  have h : len x * len y - inner x y ^ 2 =
      (x.1*y.2.1 - x.2.1*y.1)^2 + (x.2.1*y.2.2 - x.2.2*y.2.1)^2 +
      (x.2.2*y.1 - x.1*y.2.2)^2 := by simp [len,inner]; ring
  exact sub_nonneg.mp (h ▸ (by positivity :
    0 ≤ (x.1*y.2.1 - x.2.1*y.1)^2 + (x.2.1*y.2.2 - x.2.2*y.2.1)^2 +
      (x.2.2*y.1 - x.1*y.2.2)^2))

theorem transverse (ha : dot a.1 a.1 = 1) (hb : dot b.1 b.1 = 1)
    {u : R} (ht : err (lift c.1) u < inner u (lift (cross a.1 b.1))^2) :
    det a b c ≠ 0 := by
  intro e
  have h : dot c.1 (cross a.1 b.1) = det a b c := by
    simp [det,dot,cross]; ring
  have sub : inner (lift c.1 - u) (lift (cross a.1 b.1)) =
      -inner u (lift (cross a.1 b.1)) := by
    have t : inner (lift c.1) (lift (cross a.1 b.1)) = 0 := by
      rw [lift_dot,h,e,Rat.cast_zero]
    simp [inner] at t ⊢
    linarith only [t]
  have le := (cauchy_all (lift c.1-u) (lift (cross a.1 b.1))).trans
    (mul_le_of_le_one_right (nonneg _) (len_cross ha hb))
  rw [sub,neg_sq] at le
  exact ht.not_ge le

theorem shell_step (h : det a b c ≠ 0) (ht : t ≠ 0) (hc : dot c.1 c.1 = 1)
    (ha : dot a.1 a.1 = 1) (hb : dot b.1 b.1 = 1)
    {u v₀ : R} (hu : len u = 1) (hv : inner v₀ u = 0) (m : ℕ)
    (rel : err (lift (rear a b c t - meet a b c)) v₀ ≤
      step (m+4)^2 * len (lift (rear a b c t - meet a b c)))
    (tr : step m^2 < inner u (lift (cross a.1 b.1))^2)
    {x : V} (hx : err (lift x) u ≤ 3*step (m+4)^2) :
    let d := pass a b c t x
    dot d.1 d.1 = 1 ∧ err (lift d.1) u ≤ step m^2 ∧ det a b d ≠ 0 ∧
    meet a b d = meet a b c ∧ rear a b d t = rear a b c t := by
  have f := rear_facts h ht
  have g := guard_bits m
  have z := transmitted_error hc (sub_ne_zero.mpr f.1) (by rw [dot_sub,f.2,sub_self])
    hu hv rel hx (by linarith only [g.1])
  have close : err (lift (pass a b c t x).1) u ≤ step m^2 :=
    z.2.2.trans (by linarith only [g.2])
  have nz := transverse ha hb (close.trans_lt tr)
  exact ⟨z.1,close,nz,matched h ht hc nz⟩

end
#print axioms matched
#print axioms pass_height
#print axioms shell_step
end SaddleMount.EffectivePlane
