import DividerMotionGeometry

noncomputable section
namespace SaddleShell.DividerMotion
open Set
open scoped Classical
variable {ι : Type} {μ t : ℝ} {A B : Plate μ t} {J : Joint} {P Q Z : Point}

namespace Plate
def wrap (A : Plate μ t) (k : A.Edge) : A.Face :=
  if h : 0 < (A.K k).shift then .strip k h else .front

def deck (A : Plate μ t) (P : Point) : A.Face := if P.2.2 = 0 then .front else .back

theorem which (A : Plate μ t) {l : A.Face} (h : A.physical P ∈ l.polygon) :
    l = A.deck P ∨ ∃ k, 0 < (A.K k).shift ∧ OnSide A.K k P.1 P.2.1 P.2.2 ∧ l = A.wrap k := by
  obtain ⟨Q,hq,he⟩ := h
  obtain rfl := A.physical_inj he
  cases l with
  | front => exact .inl (by rw [deck,ite_eq_left (show Q.2.2 = 0 from hq.2)])
  | back =>
    have hn := (show Q.2.2 = 1 from hq.2).trans_ne one_ne_zero
    exact .inl (by rw [deck,ite_eq_right hn])
  | strip k h => exact .inr ⟨k,h,hq,by simp only [wrap,h,↓reduceDIte]⟩

theorem limited (S : Panel.Sized A.K μ t) {j : A.Edge}
    (hs : OnSide A.K j P.1 P.2.1 P.2.2) :
    ∃ b : A.Face, ∀ l : A.Face, A.physical P ∈ l.polygon →
      l = A.deck P ∨ l = b ∨ (0 < (A.K j).shift ∧ l = A.wrap j) := by
  let M := A.model S A.F.corners
  obtain ⟨k,hk⟩ := M.other_side j (P := P) hs
  refine ⟨A.wrap k,fun l hl => ?_⟩
  rcases A.which hl with h|⟨e,he,hs',eq⟩
  · exact .inl h
  by_cases h : j = e
  · subst e
    exact .inr (.inr ⟨he,eq⟩)
  exact .inr (.inl (eq.trans (congrArg A.wrap (hk e h hs'))))

theorem two (S : Panel.Sized A.K μ t) {j : A.Edge}
    (hs : OnSide A.K j P.1 P.2.1 P.2.2) (hn : (A.K j).shift ≤ 0) :
    ∃ a b : A.Face, ∀ l : A.Face, A.physical P ∈ l.polygon → l = a ∨ l = b := by
  obtain ⟨b,hb⟩ := limited S hs
  exact ⟨A.deck P,b,fun l hl => (hb l hl).imp_right
    (fun h => h.resolve_right (fun e => hn.not_gt e.1))⟩

theorem three (A : Plate μ t) (S : Panel.Sized A.K μ t) (P : Point) :
    ∃ a b c : A.Face, ∀ l : A.Face, A.physical P ∈ l.polygon → l = a ∨ l = b ∨ l = c := by
  by_cases h : ∃ j, OnSide A.K j P.1 P.2.1 P.2.2
  · obtain ⟨j,hs⟩ := h
    obtain ⟨b,hb⟩ := limited S hs
    exact ⟨A.deck P,b,A.wrap j,fun l hl =>
      (hb l hl).imp_right (fun e => e.imp_right And.right)⟩
  refine ⟨A.deck P,.front,.back,fun l hl => ?_⟩
  exact .inl ((A.which hl).resolve_right (fun ⟨k,_,hk,_⟩ => h ⟨k,hk⟩))
end Plate

namespace Tree
variable {T : Tree ι μ t} {i j k : ι}

def occupied (T : Tree ι μ t) (Z : Point) (i : ι) :=
  ∃ P ∈ cell (T.plate i).K, (T.plate i).physical P = Z

theorem occupied.contact (h0 : T.Safe 0) (hi : T.occupied Z i) (hj : T.occupied Z j)
    (h : i ≠ j) : T.edge i j ∨ T.edge j i := by
  by_contra! he
  obtain ⟨P,hp,rfl⟩ := hi
  obtain ⟨Q,hq,eq⟩ := hj
  exact T.cells_far h0 ⟨h,he.1,he.2⟩ hp hq eq.symm

theorem occupied.length (h0 : T.Safe 0) (hi : T.occupied Z i) (hj : T.occupied Z j)
    (h : i ≠ j) : (T.path i).length + 1 = (T.path j).length ∨
      (T.path j).length + 1 = (T.path i).length := by
  rcases hi.contact h0 hj h with e|e
  · exact .inl (by rw [T.path_eq _ _ e]; rfl)
  · exact .inr (by rw [T.path_eq _ _ e]; rfl)

theorem occupied.only (h0 : T.Safe 0) (hi : T.occupied Z i) (hj : T.occupied Z j)
    (h : i ≠ j) (hk : T.occupied Z k) : k = i ∨ k = j := by
  by_contra! bad
  have a := hi.length h0 hj h
  have b := hk.length h0 hi bad.1
  have c := hk.length h0 hj bad.2
  omega

variable {α : Type*} (G : T.Labels α)
theorem Physical.adjacent_pair (H : T.Physical) (h0 : T.Safe 0)
    (hi : T.occupied Z i) (hj : T.occupied Z j) (h : i ≠ j) :
    ∃ a b, ∀ l : (T.plate i).Face, Z ∈ l.polygon → G.name i l = a ∨ G.name i l = b := by
  have e := hi.contact h0 hj h
  obtain ⟨P,hp,rfl⟩ := hi
  obtain ⟨Q,hq,eq⟩ := hj
  have hs : ∃ k, OnSide (T.plate i).K k P.1 P.2.1 P.2.2 ∧
      ((T.plate i).K k).shift ≤ 0 := by
    rcases e with e|e
    · let F := T.fit i j e
      exact ⟨F.parent,(F.closed hp hq eq.symm).1,
        neg_nonneg.mp (F.pShift.symm ▸ ((T.joint j).initial.size (T.plate i).thick).1.le)⟩
    · let F := T.fit j i e
      exact ⟨F.child,(F.closed hq hp eq).2.1,
        neg_nonneg.mp (F.cShift.symm ▸ ((T.joint i).initial.size (T.plate i).thick).1.le)⟩
  obtain ⟨k,hk,hn⟩ := hs
  obtain ⟨a,b,ha⟩ := Plate.two (H.sized i) hk hn
  exact ⟨G.name i a,G.name i b,fun l hl =>
    (ha l hl).imp (congrArg (G.name i)) (congrArg (G.name i))⟩

theorem Physical.labels (H : T.Physical) (h0 : T.Safe 0) (Z : Point) :
    ∃ a b c d, ∀ e, G.contains Z e → e = a ∨ e = b ∨ e = c ∨ e = d := by
  by_cases h : ∃ i, T.occupied Z i
  · obtain ⟨i,hi⟩ := h
    by_cases k : ∃ j, T.occupied Z j ∧ i ≠ j
    · obtain ⟨j,hj,hij⟩ := k
      obtain ⟨a,b,ha⟩ := H.adjacent_pair G h0 hi hj hij
      obtain ⟨c,d,hc⟩ := H.adjacent_pair G h0 hj hi hij.symm
      refine ⟨a,b,c,d,?_⟩
      rintro _ ⟨k,l,x,rfl,hx,he⟩
      have hk : T.occupied Z k := ⟨x.pos,x.mem,x.start.symm.trans he⟩
      rcases hi.only h0 hj hij hk with rfl|rfl
      · exact (ha l (l.mem.mpr ⟨x,hx,he⟩)).imp_right Or.inl
      · exact .inr (.inr (hc l (l.mem.mpr ⟨x,hx,he⟩)))
    obtain ⟨P,hp,he⟩ := hi
    obtain ⟨a,b,c,ha⟩ := (T.plate i).three (H.sized i) P
    refine ⟨G.name i a,G.name i b,G.name i c,G.name i c,?_⟩
    rintro _ ⟨j,l,x,rfl,hx,eq⟩
    have hij : i = j := by
      by_contra hne
      exact k ⟨j,⟨x.pos,x.mem,x.start.symm.trans eq⟩,hne⟩
    subst j
    rw [← he] at eq
    rcases ha l (l.mem.mpr ⟨x,hx,eq⟩) with rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
  let a := G.name T.hub .front
  refine ⟨a,a,a,a,?_⟩
  rintro _ ⟨j,l,x,rfl,_,eq⟩
  exact (h ⟨j,x.pos,x.mem,x.start.symm.trans eq⟩).elim

theorem Physical.valence (H : T.Physical) (h0 : T.Safe 0) (Z : Point) :
    {d | G.contains Z d}.Finite ∧ {d | G.contains Z d}.ncard ≤ 4 := by
  obtain ⟨a,b,c,d,h⟩ := H.labels G h0 Z
  have hs : {e | G.contains Z e} ⊆ ({a,b,c,d} : Set α) := fun e he => h e he
  have hf : ({a,b,c,d} : Set α).Finite :=
    (((finite_singleton d).insert c).insert b).insert a
  refine ⟨hf.subset hs,(ncard_le_ncard hs hf).trans ?_⟩
  have h1 := ncard_insert_le a ({b,c,d} : Set α)
  have h2 := ncard_insert_le b ({c,d} : Set α)
  have h3 := ncard_insert_le c ({d} : Set α)
  rw [ncard_singleton] at h3
  omega

end Tree
#print axioms Tree.Physical.valence
end SaddleShell.DividerMotion

namespace FreeNet.Distributed.DividerTree.Slabs.Actual
open SaddleShell SaddleShell.DividerMotion Set
variable {q : ℕ} {B : Type} {μ t : ℝ} {m : B → Support q}
  {T : Tree (Panel q B) μ t} (X : Actual m T)

theorem valence (G : T.Physical) (h0 : T.Safe 0) (P : Point) :
    {d | P ∈ X.polygon d}.Finite ∧ {d | P ∈ X.polygon d}.ncard ≤ 4 := by
  have he : {d | P ∈ X.polygon d} = {d | X.labels.contains P d} :=
    Set.ext (fun d => X.contains P d)
  rw [he]
  exact G.valence X.labels h0 P

#print axioms valence
end FreeNet.Distributed.DividerTree.Slabs.Actual
