import ShellTrace

noncomputable section
namespace SaddleShell
open Real Set
variable {ι : Type*} {H : Ports ι} {μ : ℝ} {F : Family H μ} {C : Cuts F}
  {m : Option ι} {i : ι}

abbrev Cuts.Mark.home (p : C.Mark m) := (F.panel m).physical p.pos

theorem Cuts.front_point (C : Cuts F) {P : Point} (hp : P ∈ H.block m)
    (hz : P.2.2 = 0) :
    ∃ p : C.Mark m, p.on .front ∧ p.home = (F.panel m).chart P := by
  let M := F.panel m
  let q := M.localMap P
  have h : q ∈ cell M.K := M.local_in hp
  have e : q.2.2 = 0 := (M.local_depth hp).trans hz
  exact ⟨⟨q,none,⟨h,Or.inl e⟩,Or.inl ⟨h,Or.inl e⟩⟩,⟨rfl,e⟩,rfl⟩

theorem Cuts.anchor_at (C : Cuts F) (i : ι) (x : ℝ) (hx : x ∈ Icc (H.a i) (H.b i)) :
    let P : Point := (x,1,0)
    ∃ p : C.Mark (some i), ∃ q : C.Mark none, p.on .front ∧ q.on .front ∧
      p.home = (F.panel (some i)).chart P ∧ p.home = q.home ∧ F.proj i p.home = (0,0) := by
  intro P
  have hp : P ∈ H.block (some i) :=
    ⟨hx,⟨le_rfl,le_add_of_nonneg_right (H.tent_nonneg i x)⟩,le_rfl,zero_le_one⟩
  have hq : P ∈ H.block none :=
    ⟨⟨(H.left i).le.trans hx.1,hx.2.trans (H.right i).le⟩,⟨zero_le_one,le_rfl⟩,le_rfl,zero_le_one⟩
  obtain ⟨p,hp',ep⟩ := C.front_point hp rfl
  obtain ⟨q,hq',eq⟩ := C.front_point hq rfl
  have join := ep.trans ((F.seam i _ hp rfl).trans eq.symm)
  refine ⟨p,q,hp',hq',ep,join,?_⟩
  obtain ⟨r,_,_,e⟩ := F.leaf_section i P hp
  obtain ⟨u,_,h⟩ := F.root_section i P hq
  rw [← ep] at e
  rw [← eq,← join] at h
  have hy := congrArg Prod.snd (e.symm.trans h)
  simp only [inLeaf,P,zero_mul,sub_zero] at hy
  have sn : sin (F.φ i) ≠ 0 := by linarith [(initial_section (F.angle i)).2.2]
  have hr := (mul_eq_zero.mp hy).resolve_right sn
  rw [e,hr]
  simp [P,inLeaf]

theorem Cuts.tip (C : Cuts F) (i : ι) :
    ∃ p : C.Mark (some i), p.on .front ∧
      ∃ r, 0 < r ∧ F.proj i p.home = ray 0 0 (F.φ i) r := by
  let x := (H.a i+H.b i)/2
  have hx : H.a i < x ∧ x < H.b i := by unfold x; constructor <;> linarith [H.length i]
  have h : 0 < H.tent i x :=
    lt_max_of_lt_right (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
  let P : Point := (x,1+H.tent i x,0)
  have hp : P ∈ H.block (some i) :=
    ⟨⟨hx.1.le,hx.2.le⟩,⟨le_add_of_nonneg_right h.le,le_rfl⟩,le_rfl,zero_le_one⟩
  obtain ⟨p,hf,e⟩ := C.front_point hp rfl
  obtain ⟨r,hr,hz,he⟩ := F.leaf_section i P hp
  simp only [P,zero_mul] at hr hz
  refine ⟨p,hf,r,hr.lt_of_ne (fun h' => ?_),?_⟩
  · linarith [hz h'.symm]
  · rw [e,he]
    simp [P,ray,inLeaf]

end SaddleShell
