import StripDrift
import StripHeight

namespace SaddleMount.Strip
open ExplicitNormal EffectivePlane FreeNet.BitGrid

variable {a b c : Plane} {i j k : ℕ}

theorem Carry.flip (h : Carry i c) : Carry i (-c) := by
  obtain ⟨e,he,z⟩ := h
  refine ⟨e,he,?_⟩
  simp only [Box,Triple,col,Prod.smul_fst,Prod.smul_snd,Prod.fst_neg,Prod.snd_neg,
    smul_eq_mul,mul_neg] at z ⊢
  exact ⟨⟨z.1.1.neg,z.1.2.1.neg,z.1.2.2.neg⟩,z.2.1.neg,z.2.2⟩

theorem midpoint_height (ha : planeBound k a) (hb : planeBound k b) :
    planeBound (1+(k+k+1)) (through a b (1/2)) := by
  apply through_height ha hb
  push_cast
  exact Height.one.div Height.two

theorem Carry.child_carry (h : Carry j c)
    (ha : planeBound k a) (hb : planeBound k b) (hu : dot a.1 a.1 = 1)
    (hv : dot b.1 b.1 = 1) (ne : a.1 ≠ -b.1) (hc : dot c.1 c.1 = 1) :
    Carry (j+(16*k+21)) (child a b c) := by
  rw [show j+(16*k+21) = j + (2*(4*(1+(k+k+1)))+5) by omega]
  exact (h.step (carry (midpoint_height ha hb)) (denom_pos (midpoint hu hv ne).1 hc).ne').flip

theorem path_carry (bs : List Plane) {ε : ℚ}
    (ha : dot a.1 a.1 = 1) (hc : dot c.1 c.1 = 1)
    (hbs : bends ε bs a) (g : Carry j c)
    (hp : planeBound k a) (hs : ∀ b ∈ bs, planeBound k b) :
    Carry (j + bs.length * (16*k+21)) (path bs a c) := by
  induction bs generalizing a c j with
  | nil => simpa [path] using g
  | cons b bs ih =>
    obtain ⟨hb,ne,_,rest⟩ := hbs
    have t := hs b (List.mem_cons_self ..)
    have y := ih hb (child_unit ha hb ne hc) rest (g.child_carry hp t ha hb ne hc)
        t (fun p h => hs p (List.mem_cons_of_mem b h))
    rw [path,List.length_cons,Nat.succ_mul,← add_assoc,add_right_comm]
    exact y

theorem path_height (bs : List Plane) {ε : ℚ}
    (ha : dot a.1 a.1 = 1) (hc : dot c.1 c.1 = 1)
    (hbs : bends ε bs a) (g : planeBound j c)
    (hp : planeBound k a) (hs : ∀ b ∈ bs, planeBound k b) :
    planeBound (4*j + bs.length * (16*k+21)) (path bs a c) :=
  (path_carry bs ha hc hbs (carry g) hp hs).height

theorem det_flip (a b c : Plane) : det a b (-c) = -det a b c := by
  simp [det,cross,dot]
  ring

theorem child_seam (ha : dot a.1 a.1 = 1) (hb : dot b.1 b.1 = 1)
    (hne : a.1 ≠ -b.1) (hc : dot c.1 c.1 = 1) (h : det a b c ≠ 0) :
    let d := child a b c
    det a b d ≠ 0 ∧ meet a b d = meet a b c ∧
      ∀ s : ℚ, rear a b d s = rear a b c s := by
  intro d
  have hz := (midpoint ha hb hne).1
  have hd : det a b d ≠ 0 := by
    rw [show d = - move (through a b (1/2)) c by rfl,det_flip]
    exact neg_ne_zero.mpr (det_ne h hz hc)
  have f (s : ℚ) : rear a b d s = rear a b c s := by
    rw [← rear_same h hz hc s]
    obtain ⟨u,v,w⟩ := incidence (a:=offset a s) (b:=offset b s)
      (c:=move (through a b (1/2)) c) (det_ne h hz hc)
    refine meet_eq (a:=offset a s) (b:=offset b s) (c:=d) hd u v ?_
    change dot _ (-(move (through a b (1/2)) c).1) = -(move (through a b (1/2)) c).2
    rw [← w]
    simp [dot,rear]
    ring
  have r := f 0
  simp only [rear,offset,add_zero,Prod.mk.eta] at r
  exact ⟨hd,r,f⟩

theorem certified (bs : List Plane) {ε : ℚ}
    (ha : dot a.1 a.1 = 1) (hc : dot c.1 c.1 = 1) (hca : c.1 ≠ a.1)
    (hbs : bends ε bs a) (g : planeBound j c)
    (hp : planeBound k a) (hs : ∀ b ∈ bs, planeBound k b) :
    let v := path bs a c
    let w := last bs a
    planeBound (4*j + bs.length * (16*k+21)) v ∧ dot v.1 v.1 = 1 ∧ v.1 ≠ w.1 ∧
      distSq (tangent w v).1 (parallel bs a (tangent a c).1) ≤ (bs.length:ℚ)^2 * ε :=
  ⟨path_height bs ha hc hbs g hp hs,path_error bs ha hc hca hbs⟩

#print axioms child_seam
#print axioms certified

end SaddleMount.Strip
