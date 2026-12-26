import FlatChange

noncomputable section
namespace SaddleMount.TrianglePair.Flat
open SaddleShell ExplicitNormal EffectivePlane ExplicitFile FiniteDrawing
open scoped Classical

theorem polar {u v : ℝ} (h : u^2 + v^2 = 1) :
    ∃ t, Real.cos t = u ∧ Real.sin t = v := by
  have c := Real.cos_arccos (x:=u) (by nlinarith [sq_nonneg (u+1),sq_nonneg v])
    (by nlinarith [sq_nonneg (u-1),sq_nonneg v])
  have s : Real.sin (Real.arccos u) = |v| := by
    rw [Real.sin_arccos,show 1-u^2 = v^2 by linarith,Real.sqrt_sq_eq_abs]
  rcases le_total 0 v with g|g
  · exact ⟨_,c,s.trans (abs_of_nonneg g)⟩
  exact ⟨-Real.arccos u,by rw [Real.cos_neg,c],by rw [Real.sin_neg,s,abs_of_nonpos g,neg_neg]⟩

theorem turn_to (x y : R) (p : x.2.2 = 0) (q : y.2.2 = 0) (e : len x = len y)
    (nz : len x ≠ 0) : ∃ t, spin t x = y := by
  have s : (inner x y / len x)^2 + (det x y / len x)^2 = 1 := by
    rw [div_pow,div_pow,← add_div,planar p q,←e]
    field_simp
    ring
  obtain ⟨t,a,b⟩ := polar s
  refine ⟨t,?_⟩
  unfold spin
  rw [a,b]
  ext <;> simp only [p,q] <;> field_simp <;> simp only [inner,det,len,p,q] <;> ring

theorem to_base {n d : V} (u : dot n n = 1) (v : dot d n = 0) :
    ∃ w : V, w.2.2 = 0 ∧ dot w w = dot d d := by
  let z : V := (0,0,1)
  by_cases bad : n+z = 0
  · have g : n = -z := eq_neg_of_add_eq_zero_left bad
    exact ⟨d,by simpa [g,z,dot] using v,rfl⟩
  have eq := rotate_inner (unit_ne u) bad d n
  rw [rotate_normal u (by norm_num [z,dot]) bad,v] at eq
  exact ⟨rotate n z d,by simpa [dot,z] using eq,rotate_inner (unit_ne u) bad d d⟩

def changeRow (a : R) (t : ℝ) (l : Row) : Row :=
  l.map (fun v => (v.1,move a 0 t 4 v.2))

theorem sync (F : Net) (a : R) (t : ℝ) :
    Nonempty (Change (data F) (data (F.map (changeRow a t))) a 0 t) := by
  refine ⟨⟨finCongr (by simp),fun i => ?_⟩⟩
  simp only [data,List.get_eq_getElem,List.getElem_map,finCongr_apply,changeRow,List.map_map,List.toFinset_map,Finset.image_image]
  <;> rfl

theorem Fits.change {l : Row} (h : Fits l) {a : R} (z : a.2.2 = 0) (t : ℝ) :
    Fits (changeRow a t l) := by
  obtain ⟨n,u,k⟩ := h.plane
  refine ⟨⟨n,u,?_⟩,?_,?_⟩
  · intro p hp q hq
    obtain ⟨p,ip,rfl⟩ := List.mem_map.mp hp
    obtain ⟨q,iq,rfl⟩ := List.mem_map.mp hq
    exact k p ip q iq
  · intro p hp
    obtain ⟨p,ip,rfl⟩ := List.mem_map.mp hp
    simp [move,spin,z,h.flat p ip]
  · intro p hp q hq
    obtain ⟨p,ip,rfl⟩ := List.mem_map.mp hp
    obtain ⟨q,iq,rfl⟩ := List.mem_map.mp hq
    have e (x y : R) : err x y = sqDist x y := by simp [err,len,inner,sqDist,sq]
    rw [e,moved,←e]
    exact h.rigid p ip q iq

theorem Hinge.change {l m : Row} (h : Hinge m l) (x : R) (t : ℝ) :
    Hinge (changeRow x t m) (changeRow x t l) := by
  obtain ⟨a,am,b,bm,al,bl,e⟩ := h
  exact ⟨_,List.mem_map_of_mem am,_,List.mem_map_of_mem bm,
    List.mem_map_of_mem al,List.mem_map_of_mem bl,e⟩

theorem Accessible.change {F : Net} {m l : Row} (h : Accessible F m l) (x : R) (t : ℝ) :
    Accessible (F.map (changeRow x t)) (changeRow x t m) (changeRow x t l) := by
  induction h with
  | root => exact .root
  | next _ hinge mem ih => exact .next ih (hinge.change x t) (List.mem_map_of_mem mem)

end SaddleMount.TrianglePair.Flat
end
