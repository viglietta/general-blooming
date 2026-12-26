import ShellCreaseAngle

namespace SaddleShell
noncomputable section
open Set Real

variable {ι : Type*} {H : Ports ι} {μ : ℝ} {F : Family H μ}
    {i : ι} {X Y U V : Point}

namespace Crease

theorem transverse (F : Family H μ) (i : ι)
    (h : (F.panel none).E.f X = (F.panel (some i)).E.f U)
    (k : (F.panel none).E.f Y = (F.panel (some i)).E.f V)
    (hn : Proper (sub3 X Y))
    (hr : Narrow (sub3 X Y)) (hs : Narrow (sub3 U V)) : False := by
  have hp := congrArg (F.proj i) h
  have hq := congrArg (F.proj i) k
  rw [F.rootBasis,F.leafBasis] at hp hq
  apply cones_disjoint (F.angle i)
    (radial_bound ((F.panel none).K (F.root i)) hr)
    (radial_bound ((F.panel (some i)).K (F.blade i)) hs)
    (vertical_ne hn hr)
  · have ha := congrArg Prod.fst hp
    have hb := congrArg Prod.fst hq
    simp only [inLeaf,radial] at ha hb ⊢
    linarith
  · have ha := congrArg Prod.snd hp
    have hb := congrArg Prod.snd hq
    simp only [inLeaf,sectionAt,radial] at ha hb ⊢
    linarith

theorem cross_cell (C : Cuts F) (a : Cuts.Label F none) (b : Cuts.Label F (some i)) :
    ¬ PlanarFace (C.polygon ⟨none,a⟩ ∪ C.polygon ⟨some i,b⟩) := by
  rintro ⟨P,Q,hne,he⟩
  obtain ⟨x,rfl⟩ := (F.panel none).E.onto P
  obtain ⟨y,rfl⟩ := (F.panel none).E.onto Q
  obtain ⟨u,hu⟩ := (F.panel (some i)).E.onto ((F.panel none).E.f x)
  obtain ⟨v,hv⟩ := (F.panel (some i)).E.onto ((F.panel none).E.f y)
  apply transverse F i hu.symm hv.symm (proper (E := (F.panel none).E) hne)
  · exact narrow C a (form_of_plane C a fun Z hz => he Z (.inl hz))
  · apply narrow C b
    apply form_of_plane C b
    rw [hu,hv]
    exact fun Z hz => he Z (.inr hz)

end Crease
namespace Cuts

variable (C : Cuts F)

theorem noncoplanar {d e : Id F} (hne : d ≠ e) (hh : (C.Joint d e).Nonempty) :
    ¬ PlanarFace (C.polygon d ∪ C.polygon e) := by
  intro hp
  rcases d with ⟨_|i,a⟩ <;> rcases e with ⟨_|j,b⟩
  · exact hne (congrArg (Sigma.mk none) (Crease.same_cell C hh hp))
  · exact Crease.cross_cell C a b hp
  · rw [union_comm] at hp
    exact Crease.cross_cell C b a hp
  · by_cases h : i = j
    · subst j
      exact hne (congrArg (Sigma.mk (some i)) (Crease.same_cell C hh hp))
    · obtain ⟨R,⟨x,_,hx⟩,⟨y,_,hy⟩⟩ := hh
      exact F.disjoint_cells (P := x.pos) (Q := y.pos) h
        x.exterior.1 y.exterior.1 (hx.trans hy.symm)

theorem folded_hinge {d e : Id F} (h : C.Adjacent d e) :
    Segment (C.Joint d e) ∧ ¬ PlanarFace (C.polygon d ∪ C.polygon e) := by
  have hs := C.hinge_segment h
  refine ⟨hs,C.noncoplanar ?_ ?_⟩
  · intro he
    subst e
    rcases (C.adj_iff).mp h with hh|hh <;> exact (Nat.ne_of_lt (Nat.lt_succ_self _)) hh.1
  · obtain ⟨X,Y,_,he⟩ := hs
    rw [he]
    exact ⟨_,0,⟨le_rfl,zero_le_one⟩,rfl⟩

end Cuts
end
end SaddleShell
