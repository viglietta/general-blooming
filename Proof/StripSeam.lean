import StripTransport

namespace SaddleMount.Strip
open ExplicitNormal EffectivePlane

variable {a b c z : Plane}

theorem through_incident {p : V} {s : ℚ} (ha : dot p a.1 = a.2+s)
    (hb : dot p b.1 = b.2+s) (t : ℚ) : dot p (through a b t).1 = (through a b t).2 := by
  change dot p (t • (a.1-b.1)) = t * (a.2-b.2)
  rw [dot_comm,dot_scale,dot_sub,dot_comm a.1,dot_comm b.1,ha,hb]
  ring

theorem incident {p : V} (hp : dot p c.1 = c.2) (hz : dot p z.1 = z.2) :
    dot p (move z c).1 = (move z c).2 := by
  change dot p ((denom z c)⁻¹ • ((-gap z) • c.1 + (2 * eval z (col c)) • z.1)) =
    (denom z c)⁻¹ * ((-gap z) * c.2 + (2 * eval z (col c)) * z.2)
  rw [dot_comm,dot_scale,dot_add,dot_scale,dot_scale,dot_comm c.1,dot_comm z.1,hp,hz]

theorem det_update (a b c : Plane) (t : ℚ) :
    let z := through a b t
    det a b (move z c) = -(gap z) * det a b c / denom z c := by
  intro z
  have id (u v : ℚ) :
      dot a.1 (cross b.1 (u • c.1 + v • z.1)) = u * det a b c := by
    simp [z,through,det,dot,cross]
    ring
  change dot a.1 (cross b.1 ((denom z c)⁻¹ •
    ((-gap z) • c.1 + (2 * eval z (col c)) • z.1))) = _
  rw [smul_add,smul_smul,smul_smul,id]
  ring

theorem det_ne (h : det a b c ≠ 0) {t : ℚ} (hz : 0 < gap (through a b t))
    (hc : dot c.1 c.1 = 1) : det a b (move (through a b t) c) ≠ 0 := by
  rw [det_update]
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hz.ne') h) (denom_pos hz hc).ne'

theorem meet_same (h : det a b c ≠ 0) {t : ℚ} (hz : 0 < gap (through a b t))
    (hc : dot c.1 c.1 = 1) :
    meet a b (move (through a b t) c) = meet a b c := by
  obtain ⟨pa,pb,pc⟩ := incidence h
  apply meet_eq (det_ne h hz hc) pa pb
  apply incident pc
  exact through_incident (s:=0) (pa.trans (add_zero _).symm) (pb.trans (add_zero _).symm) t

theorem rear_same (h : det a b c ≠ 0) {t : ℚ} (hz : 0 < gap (through a b t))
    (hc : dot c.1 c.1 = 1) (s : ℚ) :
    rear a b (move (through a b t) c) s = rear a b c s := by
  obtain ⟨pa,pb,pc⟩ := incidence (a:=offset a s) (b:=offset b s) (c:=c) h
  exact meet_eq (a:=offset a s) (b:=offset b s) (c:=move (through a b t) c)
      (det_ne h hz hc) pa pb (incident pc (through_incident (a:=a) (b:=b) (s:=s) pa pb t))

theorem seam (h : det a b c ≠ 0) {t : ℚ} (hz : 0 < gap (through a b t))
    (hc : dot c.1 c.1 = 1) :
    let d := move (through a b t) c
    dot d.1 d.1 = 1 ∧ det a b d ≠ 0 ∧ meet a b d = meet a b c ∧
    ∀ s : ℚ, rear a b d s = rear a b c s :=
  ⟨move_unit hz hc, det_ne h hz hc, meet_same h hz hc, rear_same h hz hc⟩

#print axioms through_incident
#print axioms det_update
#print axioms seam

end SaddleMount.Strip
