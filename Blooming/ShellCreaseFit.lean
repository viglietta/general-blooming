import ShellCreaseFrames

namespace SaddleShell
noncomputable section
open Set Real
variable {ι : Type*} {H : Ports ι} {μ : ℝ} {F : Family H μ}

namespace Family
variable (F : Family H μ)

theorem free_edge (m : Option ι) : ∃ j, ¬ F.joinedSide m j := by
  let M := F.panel m
  let j : Fin (M.n+1) := 0
  by_cases h : F.joinedSide m j
  · obtain ⟨k,_,_,⟨A⟩,_⟩ := M.F.ends j
    refine ⟨k,fun hk => ?_⟩
    have hp := M.F.transported A (show (0:ℝ) ∈ UnitRange from ⟨le_rfl,zero_le_one⟩)
    have hm : (A.X 0,A.Y 0,0) ∈ M.localMap '' H.block m := M.local_image.symm.subset hp.1.1
    obtain ⟨P,hp',he⟩ := hm
    apply A.different
    apply F.single_join h hk hp'
    · change (M.K j).slack (M.localMap P).1 (M.localMap P).2.1 (M.localMap P).2.2 = _
      rw [he]
      exact hp.1.2
    · change (M.K k).slack (M.localMap P).1 (M.localMap P).2.1 (M.localMap P).2.2 = _
      rw [he]
      exact hp.2.1
  · exact ⟨j,h⟩

theorem negative_join {m : Option ι} {j : Fin ((F.panel m).n+1)} (h : F.joinedSide m j) :
    ((F.panel m).K j).shift < 0 := by
  cases m with
  | none =>
    obtain ⟨i,rfl⟩ := h
    have he : -((F.panel none).K (F.root i)).shift = F.dx i := F.droot i
    linarith [(F.dx_bounds i).1,sq_nonneg (μ^10)]
  | some i =>
    change F.blade i = j at h
    subst j
    have he : -((F.panel (some i)).K (F.blade i)).shift = F.dy i := F.dleaf i
    linarith [(F.dy_bounds i).1,sq_nonneg (μ^10)]

theorem cuts_iff : Nonempty (Cuts F) ↔
    ∀ m j, ¬ F.joinedSide m j → 0 < ((F.panel m).K j).shift := by
  constructor
  · exact fun ⟨C⟩ => C.outward
  · intro hp
    obtain ⟨j,hj⟩ := F.free_edge none
    obtain ⟨b,_,hb⟩ := Finset.exists_max_image Finset.univ
      (fun j => ((F.panel none).K j).shift) Finset.univ_nonempty
    have hh := (hp none j hj).trans_le (hb j (Finset.mem_univ j))
    exact ⟨b,fun h => (F.negative_join h).not_ge hh.le,hp,fun j => hb j (Finset.mem_univ _)⟩

end Family

namespace Placement

theorem mix_dist (R P Q : Point) (u : ℝ) :
    sqDist R (mix3 P Q u) = (1-u)*sqDist R P + u*sqDist R Q - u*(1-u)*sqDist P Q := by
  simp only [sqDist,mix3]
  ring

theorem dist_zero {P Q : Point} (h : sqDist P Q = 0) : P = Q := by
  have h1 := sq_nonneg (P.1-Q.1)
  have h2 := sq_nonneg (P.2.1-Q.2.1)
  have h3 := sq_nonneg (P.2.2-Q.2.2)
  unfold sqDist at h
  exact Prod.ext (by nlinarith) (Prod.ext (by nlinarith) (by nlinarith))

def ofRigid (f : Point → Point) (hc : Continuous f)
    (hr : ∀ P Q, sqDist (f P) (f Q) = sqDist P Q) : Placement where
  f := f
  cont := hc
  rigid := hr
  affine := by
    intro P Q u
    apply dist_zero
    rw [mix_dist,hr,hr,hr,← mix_dist]
    simp [sqDist]

variable (W : Point ≃ₜ Point) (hw : ∀ P Q, sqDist (W P) (W Q) = sqDist P Q)
  (I : Side) (φ : ℝ)

def rootPlacement : Placement :=
  ofRigid (fun P => W.symm (I.bridgeFrame P)) (W.symm.continuous.comp I.bridgeFrame.continuous)
    (fun P Q => by
      rw [← hw,Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply,I.bridgeFrame_rigid])

theorem rootPlacement_eq (P : Point) :
    W ((rootPlacement W hw I).f P) = bridgeCoordinates I P :=
  W.apply_symm_apply _

def reflected (φ : ℝ) (P : Point) : Point :=
  ((inLeaf φ P.1 P.2.1).1,(inLeaf φ P.1 P.2.1).2,P.2.2)

theorem reflected_rigid (P Q : Point) :
    sqDist (reflected φ P) (reflected φ Q) = sqDist P Q := by
  simp only [reflected,inLeaf,sqDist]
  linear_combination ((P.1-Q.1)^2+(P.2.1-Q.2.1)^2)*sin_sq_add_cos_sq φ

def leafPlacement : Placement :=
  ofRigid (fun P => W.symm (reflected φ (I.hingeFrame P)))
    (W.symm.continuous.comp ((show Continuous (reflected φ) by
      unfold reflected inLeaf; fun_prop).comp I.hingeFrame.continuous))
    (fun P Q => by
      rw [← hw,Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply,
        reflected_rigid,I.hingeFrame_rigid])

theorem leafPlacement_eq (P : Point) :
    ((W ((leafPlacement W hw I φ).f P)).1,(W ((leafPlacement W hw I φ).f P)).2.1) =
      inLeaf φ (sectionAt I P).1 P.2.2 := by
  have hh : W ((leafPlacement W hw I φ).f P) = reflected φ (I.hingeFrame P) :=
    W.apply_symm_apply _
  rw [hh]
  change inLeaf φ (I.hingeFrame P).1 (I.hingeFrame P).2.1 = _
  rw [congrArg Prod.fst (I.hingeFrame_section P)]
  rfl

end Placement
end
end SaddleShell
