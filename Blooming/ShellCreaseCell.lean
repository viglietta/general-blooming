import ShellCreaseNormal

namespace SaddleShell
noncomputable section
open Set
namespace Crease

variable {ι : Type*} {H : Ports ι} {μ : ℝ} {F : Family H μ}
    {m : Option ι} {D : Set Point} {N X Y : Point} {p t : ℝ}

def Proper (N : Point) : Prop := ¬ (N.1 = 0 ∧ N.2.1 = 0 ∧ N.2.2 = 0)

theorem proper {E : Placement} (h : E.f X ≠ E.f Y) : Proper (sub3 X Y) := by
  rintro ⟨h1,h2,h3⟩
  exact h (congrArg E.f (Prod.ext (sub_eq_zero.mp h1) (Prod.ext (sub_eq_zero.mp h2)
    (sub_eq_zero.mp h3))))

theorem lateral_data {I : Side} (hn : Proper N) (ht : 0 < t) (hl : Lateral I t N) :
    ∃ k : ℝ, k ≠ 0 ∧ N.1 = k*I.a ∧ N.2.1 = k*I.b ∧ k*I.shift + N.2.2*t = 0 ∧
      N.1^2+N.2.1^2 = k^2 := by
  obtain ⟨k,hx,hy,hz⟩ := hl
  refine ⟨k,?_,hx,hy,hz,?_⟩
  · rintro rfl
    apply hn
    simp only [zero_mul, zero_add] at hx hy hz
    exact ⟨hx,hy,(mul_eq_zero.mp hz).resolve_right ht.ne'⟩
  · rw [hx,hy]
    linear_combination k^2 * I.unit

theorem base_side {I : Side} (hn : Proper N) (ht : 0 < t)
    (hb : Horizontal N) (hl : Lateral I t N) : False := by
  obtain ⟨k,hk,_,_,_,h⟩ := lateral_data hn ht hl
  rw [hb.1,hb.2] at h
  exact (sq_pos_of_ne_zero hk).ne (by linarith)

theorem side_side {I J : Side} (hn : Proper N) (ht : 0 < t)
    (hi : 0 < I.shift) (hj : 0 < J.shift)
    (hl : Lateral I t N) (hr : Lateral J t N) : I.a*J.a+I.b*J.b = 1 := by
  obtain ⟨k,hk,hx,hy,hz,h⟩ := lateral_data hn ht hl
  obtain ⟨r,_,hx',hy',hz',h'⟩ := lateral_data hn ht hr
  have heq : k = r := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.symm.trans h') with he|he
    · exact he
    · have hs := mul_ne_zero hk (add_pos hi hj).ne'
      rw [← neg_eq_iff_eq_neg.mpr he] at hz'
      exact (hs (by linarith)).elim
  subst r
  rw [← mul_left_cancel₀ hk (hx.symm.trans hx'),← mul_left_cancel₀ hk (hy.symm.trans hy')]
  linarith [I.unit]

theorem same_panel (C : Cuts F) {a b : Cuts.Label F m}
    (hn : Proper N) (ha : Form N a) (hb : Form N b)
    (hh : (C.Joint ⟨m,a⟩ ⟨m,b⟩).Nonempty) : a = b := by
  have no_opposite : ¬(C.Joint ⟨m,.front⟩ ⟨m,.rear⟩).Nonempty := by
    rintro ⟨R,hr,hs⟩
    obtain ⟨P,hp,he⟩ := (C.lies_iff _).mp hr
    obtain ⟨Q,hq,hf⟩ := (C.lies_iff _).mp hs
    have h := (F.panel m).physical_inj (he.trans hf.symm)
    subst Q
    exact zero_ne_one ((show P.2.2 = 0 from hp.2).symm.trans hq.2)
  have ht := (F.panel m).positive
  cases a <;> cases b
  · rfl
  · exact (no_opposite hh).elim
  · exact (base_side hn ht ha hb).elim
  · obtain ⟨R,hp,hq⟩ := hh
    exact (no_opposite ⟨R,hq,hp⟩).elim
  · rfl
  · exact (base_side hn ht ha hb).elim
  · exact (base_side hn ht hb ha).elim
  · exact (base_side hn ht hb ha).elim
  · rename_i i hi j hj
    have he := side_side hn ht (C.outward m i hi) (C.outward m j hj) ha hb
    have hij : i = j := by
      by_contra h
      exact ((F.panel m).F.distinct_normals h).ne he
    subst j
    rfl

theorem same_cell (C : Cuts F) {a b : Cuts.Label F m}
    (hh : (C.Joint ⟨m,a⟩ ⟨m,b⟩).Nonempty)
    (hp : PlanarFace (C.polygon ⟨m,a⟩ ∪ C.polygon ⟨m,b⟩)) : a = b := by
  obtain ⟨X,Y,hne,he⟩ := hp
  obtain ⟨x,rfl⟩ := (F.panel m).E.onto X
  obtain ⟨y,rfl⟩ := (F.panel m).E.onto Y
  exact same_panel C (proper (E := (F.panel m).E) hne)
    (form_of_plane C a (fun Z hz => he Z (.inl hz)))
    (form_of_plane C b (fun Z hz => he Z (.inr hz))) hh

end Crease
end
end SaddleShell
