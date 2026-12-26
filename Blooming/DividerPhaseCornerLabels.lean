import DividerPhaseCornerCell

noncomputable section
namespace SaddleShell.DividerMotion.Tree
open Set
variable {ι α : Type} {μ t : ℝ} {T : Tree ι μ t} {P Q Z : Point} {i j : ι}

namespace Physical
variable (G : T.Physical) (h0 : T.Safe 0)
include G h0

theorem propagate (h : (T.plate i).splitAt Z) (w : T.occupied Z j) :
    (T.plate j).splitAt Z := by
  obtain ⟨p,hp,q,hq,u,hu,rfl,n⟩ := h
  obtain ⟨l,r⟩ := G.cell_chord h0 (i := i) (j := j) hp hq hu w
  exact ⟨p,l,q,r,u,hu,rfl,n⟩

theorem one_label (L : T.Labels α)
    (h : (T.plate i).splitAt Z) (hi : T.occupied Z i) (hj : T.occupied Z j) (n : i ≠ j) :
    ∃ a, ∀ l : (T.plate i).Face, Z ∈ l.polygon → L.name i l = a := by
  have e := hi.contact h0 hj n
  obtain ⟨P,hp,rfl⟩ := hi
  obtain ⟨Q,hq,eq⟩ := hj
  have k : ∃ f, OnSide (T.plate i).K f P.1 P.2.1 P.2.2 ∧
      ((T.plate i).K f).shift ≤ 0 := by
    rcases e with e|e
    · let F := T.fit i j e
      exact ⟨F.parent,(F.closed hp hq eq.symm).1,
        neg_nonneg.mp (F.pShift.symm ▸ ((T.joint j).initial.size (T.plate i).thick).1.le)⟩
    · let F := T.fit j i e
      exact ⟨F.child,(F.closed hq hp eq).2.1,
        neg_nonneg.mp (F.cShift.symm ▸ ((T.joint i).initial.size (T.plate i).thick).1.le)⟩
  obtain ⟨f,hf,neg⟩ := k
  obtain ⟨a,ha⟩ := Plate.at_most_one (G.sized i) h hf neg
  exact ⟨L.name i a,fun l hl => congrArg (L.name i) (ha l hl)⟩

theorem two_labels (L : T.Labels α) (h : (T.plate i).splitAt Z) (hi : T.occupied Z i) :
    ∃ a b, ∀ e, L.contains Z e → e = a ∨ e = b := by
  by_cases other : ∃ j, T.occupied Z j ∧ i ≠ j
  · obtain ⟨j,hj,n⟩ := other
    obtain ⟨a,ha⟩ := G.one_label h0 L h hi hj n
    obtain ⟨b,hb⟩ := G.one_label h0 L (G.propagate h0 h hj) hj hi n.symm
    refine ⟨a,b,?_⟩
    rintro _ ⟨k,l,x,rfl,hx,eq⟩
    have hk : T.occupied Z k := ⟨x.pos,x.mem,x.start.symm.trans eq⟩
    rcases hi.only h0 hj n hk with rfl|rfl
    · exact .inl (ha l (l.mem.mpr ⟨x,hx,eq⟩))
    · exact .inr (hb l (l.mem.mpr ⟨x,hx,eq⟩))
  obtain ⟨P,_,rfl⟩ := hi
  obtain ⟨a,b,f⟩ := Plate.at_most_two (G.sized i) h
  refine ⟨L.name i a,L.name i b,?_⟩
  rintro _ ⟨k,l,x,rfl,hx,eq⟩
  have e : i = k := by
    by_contra ne
    exact other ⟨k,⟨x.pos,x.mem,x.start.symm.trans eq⟩,ne⟩
  subst k
  exact (f l (l.mem.mpr ⟨x,hx,eq⟩)).imp (congrArg (L.name i)) (congrArg (L.name i))

end Physical

theorem Labels.few (L : T.Labels α) {a b d e : α}
    (few : ∀ k, L.contains Z k → k = a ∨ k = b)
    (hd : L.contains Z d) (link : L.linked Z d e) : d = e ∨ L.adj d e := by
  induction link with
  | refl => exact .inl rfl
  | @tail k l _ step ih =>
    rcases ih with eq|adj
    · exact .inr (eq.symm ▸ step.1)
    have f := few _ hd
    have g := few _ step.2.1
    have h := few _ step.2.2
    rcases f with rfl|rfl <;> rcases g with rfl|rfl <;> rcases h with rfl|rfl <;>
      first | exact .inl rfl | exact .inr adj | exact .inr step.1

#print axioms Physical.two_labels
#print axioms Labels.few
end SaddleShell.DividerMotion.Tree
