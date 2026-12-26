import StripSocketMidpoint

noncomputable section
namespace PairedInteger.Strip.Socket
open SaddleMount ExplicitNormal EffectivePlane
open SaddleMount.Strip (value Weld parameter path last fresh tangent invert radius path_error)
open SaddleMount.Strip.Source
set_option maxHeartbeats 310000
set_option synthInstance.maxSize 512

variable {m k i r : ℕ} {A n : Plane} {pin : Fin m → Plane}

theorem inverse_make (ha : dot A.1 A.1 = 1) (hp : dot n.1 A.1 = 0) (P : ℚ) :
    (makeSide P A n).1 ≠ A.1 ∧ tangent A (makeSide P A n) = (P/2) • n := by
  let v := (P/2) • n - (1/2:ℚ) • A
  let D := dot v.1 v.1
  have u : v.1 ≠ 0 := by
    have q : dot v.1 A.1 = -(1/2) := by
      simp only [v,Prod.fst_sub,Prod.smul_fst,dot_sub,dot_scale,hp,ha]
      ring
    intro f
    rw [f] at q
    norm_num [dot] at q
  have d : 0 < D := positive u
  have a : makeSide P A n - A = D⁻¹ • v := by
    rw [←recover_side ha hp P,SaddleMount.Strip.Source.recover,add_sub_cancel_left]
  have h : distSq (makeSide P A n).1 A.1 = D⁻¹ := by
    have e := congrArg Prod.fst a
    rw [Prod.fst_sub,Prod.smul_fst] at e
    rw [distSq,e,dot_scale,dot_comm,dot_scale,show dot v.1 v.1 = D from rfl,inv_mul_cancel₀ d.ne',mul_one]
  constructor
  · intro g
    rw [g,distSq,sub_self] at h
    exact (inv_pos.mpr d).ne (by simpa [dot] using h)
  rw [tangent,invert,h,a,inv_inv,smul_inv_smul₀ d.ne']
  exact sub_add_cancel _ _

theorem forward_make {p : Fin m → Plane} {u : Fin m → ℚ} {P : ℚ}
    (ha : dot A.1 A.1 = 1) (unit : ∀ j, dot (p j).1 (p j).1 = 1)
    (perp : ∀ j, dot (p j).1 A.1 = 0) (hr : ∀ j, 1 ≤ (u j)^2)
    (hp : dot n.1 A.1 = 0) (hP : P ≠ 0) (hi : i ≤ m) :
    let bs := supports A p u i
    let l := hinges A p u i hi
    path bs A (makeSide P A n) =
      carryPlanes l (makeSide P A (effective P n (driftSum p u i))) := by
  intro bs l
  have s := (supports_spec ha unit perp hr hi).2.1
  obtain ⟨ne,t⟩ := inverse_make ha hp P
  have q := make_unit ha hp P
  have g := path_error bs ha q ne s
  have w := effective_perp hp (drift_perp perp u i) P
  have h : dot ((P/2) • n + driftSum p u i).1 A.1 = 0 := by
    rw [Prod.fst_add,Prod.smul_fst,dot_add,dot_scale,hp,drift_perp perp];ring
  have z := strip_sum ha unit perp hr q ne hi
  rw [t] at z
  rw [←recover_side ha w P,effective_shift hP,carry_recover,(carry_supports ha unit perp hr hi).1,
    (carry_supports ha unit perp hr hi).2 _ h,←z]
  exact (recover_tangent g.2.1).symm

def afterReset (pin : Fin m → Plane) (k i r : ℕ) (n : Plane) :=
  n + (correctionAt pin k i - correctionAt pin k r)

def carriedSide (A : Plane) (pin : Fin m → Plane) (k i r : ℕ) (hi : i ≤ m) (n : Plane) :=
  carryPlanes (route A pin k i hi) (makeSide (parameter k) A (afterReset pin k i r n))

theorem reset_perp (v : Arm m k A pin) (hp : dot n.1 A.1 = 0) (r : ℕ) :
    dot (n-correctionAt pin k r).1 A.1 = 0 := by
  rw [correctionAt,Prod.fst_sub,dot_sub,hp,Prod.smul_fst,dot_scale,drift_perp v.surface]
  ring

theorem Arm.reset (v : Arm m k A pin) (hi : i ≤ m)
    (hp : dot n.1 A.1 = 0) (r : ℕ) :
    path (spine A pin k i) A (makeSide (parameter k) A (n - correctionAt pin k r)) =
      carriedSide A pin k i r hi n := by
  have h : parameter k ≠ 0 := by unfold parameter; positivity
  have p := forward_make v.base v.unit v.surface (fun _ => crease_square k)
    (reset_perp v hp r) h hi
  unfold carriedSide afterReset
  rw [show n + (correctionAt pin k i - correctionAt pin k r) =
     n - correctionAt pin k r + correctionAt pin k i by abel]
  exact p

theorem carried_start (l : List Develop.Hinge) (hn : dot n.1 n.1 = 1) (hp : dot n.1 A.1 = 0)
    (k : ℕ) :
    ∃ t : Plane, dot t.1 t.1 = 1 ∧ dot t.1 (carryPlanes l A).1 = 0 ∧
      carryPlanes l (makeSide (parameter k) A n) = fresh (parameter k) (carryPlanes l A) t := by
  refine ⟨carryPlanes l n,(carry_dot l _ _).trans hn,(carry_dot l _ _).trans hp,?_⟩
  simp only [makeSide,carry_add,carry_smul,fresh,axial,lateral,normFactor,hn,mul_one]

theorem reset_start (hi : i ≤ m) (hn : dot n.1 n.1 = 1) (hp : dot n.1 A.1 = 0)
    (pin : Fin m → Plane) (k : ℕ) :
    ∃ t : Plane, dot t.1 t.1 = 1 ∧ dot t.1 (carryPlanes (route A pin k i hi) A).1 = 0 ∧
      carriedSide A pin k i i hi n = fresh (parameter k) (carryPlanes (route A pin k i hi) A) t := by
  rw [carriedSide,afterReset,sub_self,add_zero]
  exact carried_start _ hn hp k

theorem Arm.carried_weld (v : Arm m k A pin) (hi : i < m) (hp : dot n.1 A.1 = 0) (r : ℕ)
    (t : det (carryPlanes (route A pin k i hi.le) A)
      (carryPlanes (route A pin k (i+1) hi) A) (carriedSide A pin k i r hi.le n) ≠ 0) :
    Weld (carryPlanes (route A pin k i hi.le) A)
      (carryPlanes (route A pin k (i+1) hi) A) (carriedSide A pin k i r hi.le n)
      (carriedSide A pin k (i+1) r hi n) := by
  let f := spine A pin k i
  let b := SaddleMount.Strip.Source.next f A (pin ⟨i,hi⟩) (crease k)
  have h : spine A pin k (i+1) = f ++ [b] := by
    rw [spine,supports]
    simp only [dite_eq_left hi]
    rfl
  have w : carryPlanes (route A pin k (i+1) hi) A = b := by
    rw [v.plane hi,h,last_snoc]
  have s : SaddleMount.Strip.bends 4 f A :=
    (supports_spec v.base v.unit v.surface (fun _ => crease_square k) hi.le).2.1
  obtain ⟨a,d,e⟩ := push_props f v.base s (v.unit ⟨i,hi⟩) (v.surface _)
  obtain ⟨q,o,_⟩ := SaddleMount.Strip.Source.turn a d e (crease_square k)
  have d := reset_perp v hp r
  have u := (path_error f v.base (make_unit v.base d (parameter k))
    (inverse_make v.base d (parameter k)).1 s).1
  rw [v.plane hi.le,w,←v.reset hi.le hp] at t
  rw [v.plane hi.le,w,←v.reset hi.le hp,←v.reset hi hp,h,path_snoc]
  exact SaddleMount.Strip.child_weld a q o u t

#print axioms Arm.carried_weld
#print axioms reset_start
#print axioms Arm.reset
end PairedInteger.Strip.Socket
end
