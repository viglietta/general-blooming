import ShellNetTree

namespace SaddleShell
noncomputable section
open Set

variable {ι : Type*} {H : Ports ι} {μ : ℝ} {F : Family H μ}
    {i : ι} {m n : Option ι} {P Q : Point} {u v p : ℝ}

namespace Model
variable {D : Set Point} (M : Model D μ)

theorem mark_linear (j : Fin (M.n+1)) (u p : ℝ) :
    M.mark j u p = mix3 (M.mark j 0 p) (M.mark j 1 p) u := by
  unfold mark physical
  rw [← M.E.affine]
  apply congrArg M.E.f
  simp only [mix3,placed,Corners.edge,Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩

theorem mark_injective (j : Fin (M.n+1)) (hp : p ∈ UnitRange)
    (h : M.mark j u p = M.mark j v p) : u = v :=
  M.A.edge_inj M.F j hp (M.physical_inj h)

theorem on_edge (j : Fin (M.n+1)) (h : OnSide M.K j P.1 P.2.1 P.2.2) :
    ∃ u ∈ UnitRange, P = M.A.edge j u P.2.2 := by
  obtain ⟨s,hs,hx,hy⟩ := (M.F.edge_exact (M.A.l j) (M.A.r j)
    (M.A.distinct j) h.1.1).mp h
  exact ⟨s,hs,Prod.ext hx (Prod.ext hy rfl)⟩

end Model

namespace Family
variable (F : Family H μ)

theorem contact_data (hp : P ∈ cell (F.panel none).K)
    (hq : Q ∈ cell (F.panel (some i)).K)
    (h : (F.panel none).physical P = (F.panel (some i)).physical Q) :
    OnSide (F.panel none).K (F.root i) P.1 P.2.1 P.2.2 ∧
    OnSide (F.panel (some i)).K (F.blade i) Q.1 Q.2.1 Q.2.2 ∧ P.2.2 = Q.2.2 := by
  have he := congrArg (F.proj i) h
  unfold Model.physical at he
  rw [F.rootBasis,F.leafBasis] at he
  have hm : inLeaf (F.φ i) (-((F.panel (some i)).K (F.blade i)).shift)
      (F.panel (some i)).t = (-((F.panel none).K (F.root i)).shift,(F.panel none).t) := by
    rw [F.droot,F.dleaf]
    exact miter (F.angle i) _ _
  have hw := fixed_wedge hp (F.panel none).positive (F.root i)
  have hv := fixed_wedge hq (F.panel (some i)).positive (F.blade i)
  obtain ⟨_,_,hr,hl,hz⟩ := wedge_contact hm (F.panel none).positive
    (F.panel (some i)).positive hw hv he
  exact ⟨⟨hp,hr⟩,⟨hq,hl⟩,hz⟩

theorem disjoint_cells {j : ι} (hne : i ≠ j)
    (hp : P ∈ cell (F.panel (some i)).K)
    (hq : Q ∈ cell (F.panel (some j)).K) :
    (F.panel (some i)).physical P ≠ (F.panel (some j)).physical Q := by
  have hs := (F.panel (some i)).local_image
  have ht := (F.panel (some j)).local_image
  rw [← hs] at hp
  rw [← ht] at hq
  obtain ⟨X,hx,rfl⟩ := hp
  obtain ⟨Y,hy,rfl⟩ := hq
  exact F.charts.separate hx hy hne

end Family

namespace Cuts
variable (C : Cuts F)

def Joint (d e : Id F) := {R | C.Lies R d ∧ C.Lies R e}

def Segment (V : Set Point) := ∃ X Y : Point, X ≠ Y ∧ V = (fun u => mix3 X Y u) '' UnitRange

def baseId (F : Family H μ) (m : Option ι) (p : ℝ) : Id F :=
  if p = 0 then ⟨m,.front⟩ else ⟨m,.rear⟩

theorem base_lies (hp : p = 0 ∨ p = 1) {R : Point} :
    C.Lies R (baseId F m p) ↔
      ∃ P ∈ cell (F.panel m).K, P.2.2 = p ∧ (F.panel m).physical P = R := by
  rcases hp with rfl|rfl
  · rw [baseId,ite_eq_left rfl]
    constructor
    · rintro ⟨a,ha,he⟩
      exact ⟨a.pos,a.exterior.1,ha.2,he⟩
    · rintro ⟨Z,hz,hv,he⟩
      obtain ⟨a,ha,rfl⟩ := C.front_mark hz hv
      exact ⟨a,ha,he⟩
  · rw [baseId,ite_eq_right one_ne_zero]
    constructor
    · rintro ⟨a,ha,he⟩
      exact ⟨a.pos,a.exterior.1,ha.2,he⟩
    · rintro ⟨Z,hz,hv,he⟩
      obtain ⟨a,ha,rfl⟩ := C.rear_mark hz hv
      exact ⟨a,ha,he⟩

theorem joint_segment {d e : Id F} (j : Fin ((F.panel m).n+1))
    (hp : p ∈ UnitRange)
    (h : ∀ R, R ∈ C.Joint d e ↔ ∃ s ∈ UnitRange, (F.panel m).mark j s p = R) :
    Segment (C.Joint d e) := by
  let M := F.panel m
  refine ⟨M.mark j 0 p,M.mark j 1 p,fun he => zero_ne_one (M.mark_injective j hp he),?_⟩
  ext R
  rw [h]
  simp only [mem_image,← Model.mark_linear]
  rfl

theorem side_base (j : Fin ((F.panel m).n+1)) (hj : ¬ F.joinedSide m j)
    (hp : p = 0 ∨ p = 1) :
    Segment (C.Joint ⟨m,.side j hj⟩ (baseId F m p)) := by
  let M := F.panel m
  have h0 : p ∈ UnitRange := by rcases hp with rfl|rfl <;> simp [UnitRange]
  apply C.joint_segment j h0
  intro R
  change C.Lies R ⟨m,.side j hj⟩ ∧ C.Lies R (baseId F m p) ↔ _
  rw [C.base_lies hp]
  constructor
  · rintro ⟨⟨a,ha,he⟩,Z,hz,hv,hg⟩
    have heq : a.pos = Z := M.physical_inj (he.trans hg.symm)
    subst Z
    obtain ⟨s,hs,hx⟩ := M.on_edge j ha.1
    rw [hv] at hx
    exact ⟨s,hs,(congrArg M.physical hx).symm.trans he⟩
  · rintro ⟨s,hs,rfl⟩
    have hh := M.A.edge_on M.F j hs h0
    obtain ⟨a,ha,he⟩ := C.side_mark j hj (P := M.A.edge j s p) hh
    exact ⟨⟨a,ha,congrArg M.physical he⟩,M.A.edge j s p,hh.1,rfl,rfl⟩

theorem covers_segment (i : ι) (hp : p = 0 ∨ p = 1) :
    Segment (C.Joint (baseId F (some i) p) (baseId F none p)) := by
  let M := F.panel none
  let N := F.panel (some i)
  have h0 : p ∈ UnitRange := by rcases hp with rfl|rfl <;> simp [UnitRange]
  apply C.joint_segment (F.root i) h0
  intro R
  change C.Lies R (baseId F (some i) p) ∧ C.Lies R (baseId F none p) ↔ _
  rw [C.base_lies hp,C.base_lies hp]
  constructor
  · rintro ⟨⟨Y,hy,_,hY⟩,X,hx,hv,hX⟩
    have h := F.contact_data hx hy (hX.trans hY.symm)
    obtain ⟨s,hs,he⟩ := M.on_edge (F.root i) h.1
    rw [hv] at he
    exact ⟨s,hs,(congrArg M.physical he).symm.trans hX⟩
  · rintro ⟨s,hs,rfl⟩
    have hm := M.A.edge_on M.F (F.root i) hs h0
    have hn := N.A.edge_on N.F (F.blade i) hs h0
    exact ⟨⟨N.A.edge (F.blade i) s p,hn.1,rfl,F.joined i s p⟩,
      M.A.edge (F.root i) s p,hm.1,rfl,rfl⟩

theorem joint_comm (d e : Id F) : C.Joint d e = C.Joint e d := by
  ext R
  exact and_comm

theorem parent_segment (d : Id F) (h : d ≠ rootId) : Segment (C.Joint d (C.parent d)) := by
  rcases d with ⟨_|i,l⟩ <;> cases l
  · exact (h rfl).elim
  · rw [C.joint_comm]
    simpa [baseId,parent] using C.side_base C.bridge C.legal (p := 1) (.inr rfl)
  · rename_i j hj
    simpa [parent,baseId] using C.side_base j hj (p := 0) (.inl rfl)
  · simpa [parent,baseId,rootId] using C.covers_segment i (p := 0) (.inl rfl)
  · simpa [baseId,parent] using C.covers_segment i (p := 1) (.inr rfl)
  · rename_i j hj
    simpa [parent,baseId] using C.side_base j hj (p := 0) (.inl rfl)

theorem hinge_segment {d e : Id F} (h : C.Adjacent d e) : Segment (C.Joint d e) := by
  rcases h with ⟨hh,rfl⟩|⟨hh,rfl⟩
  · exact C.parent_segment d hh
  · rw [C.joint_comm]
    exact C.parent_segment e hh

end Cuts
end
end SaddleShell
