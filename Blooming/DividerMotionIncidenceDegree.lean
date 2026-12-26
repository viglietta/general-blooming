import DividerMotionIncidenceComplete

noncomputable section
namespace SaddleShell.DividerMotion
open Set
variable {ι : Type} {μ t η δ u : ℝ} {A B : Plate μ t} {J : Joint}
  {T : Tree ι μ t} {R : Blueprint ι} {Z : Point}

namespace Plate

theorem line_injective (A : Plate μ t) (r : Bool) :
    Function.Injective (fun j => A.line j (level r)) := by
  intro j k eq
  by_contra ne
  let C := A.F.corners
  have h : (1/2:ℝ) ∈ UnitRange := ⟨by norm_num,by norm_num⟩
  have hm : A.physical (C.edge j (1/2) (level r)) ∈ A.line j (level r) :=
    ⟨_,⟨C.edge_on A.F j h (level_in r),rfl⟩,rfl⟩
  rw [show A.line j (level r) = A.line k (level r) from eq] at hm
  obtain ⟨P,⟨hp,_⟩,e⟩ := hm
  obtain rfl := A.physical_inj e
  exact (C.midpoint_strict A.F ne (level_in r)).ne' hp.2

def baseCorner (A : Plate μ t) (Z : Point) : Prop :=
  ∃ r : Bool, ∃ j k : A.Edge, j ≠ k ∧
    Z ∈ A.line j (level r) ∧ Z ∈ A.line k (level r)

theorem baseCorner_of_mark (S : Panel.Sized A.K μ t) (C : Corners A.K μ)
    (r : Bool) (j : A.Edge) (hu : u = 0 ∨ u = 1) :
    A.baseCorner ((A.model S C).mark j u (level r)) := by
  have h : u ∈ UnitRange := by rcases hu with rfl|rfl <;> simp [UnitRange]
  have hm := C.edge_on A.F j h (level_in r)
  have he : ∃ k, C.endpoint j k u := by
    rcases hu with h|h
    · exact ⟨_,.inl ⟨rfl,h⟩⟩
    · exact ⟨_,.inr ⟨rfl,h⟩⟩
  obtain ⟨k,hk⟩ := he
  obtain ⟨hd,hb⟩ := C.edge_endpoint A.F hk (level_in r)
  have ne : j ≠ k := by
    rintro rfl
    exact hd (by unfold Side.det; ring)
  exact ⟨r,j,k,ne,⟨_,⟨hm,rfl⟩,rfl⟩,⟨_,⟨⟨hm.1,hb⟩,rfl⟩,rfl⟩⟩

theorem baseCorner_of_base (S : Panel.Sized A.K μ t) (r : Bool)
    (h : IsCorner (A.base r).polygon Z) : A.baseCorner Z := by
  let C := A.F.corners
  have hp : level r = 0 ∨ level r = 1 := by cases r <;> simp [level]
  change Z ∈ vertices _ at h
  rw [base_vertices S C _ hp (A.base_region r)] at h
  rcases h with ⟨j,rfl⟩|⟨j,rfl⟩
  · exact baseCorner_of_mark S C r j (.inl rfl)
  · exact baseCorner_of_mark S C r j (.inr rfl)

theorem Face.baseCorner (S : Panel.Sized A.K μ t) {l : A.Face}
    (h : IsCorner l.polygon Z) : A.baseCorner Z := by
  cases l with
  | front => exact baseCorner_of_base S false h
  | back => exact baseCorner_of_base S true h
  | strip j hj =>
    let C := A.F.corners
    have hm := SparseSides.extremal_mem (strip_hull S C j hj ▸ h)
    simp only [mem_insert_iff,mem_singleton_iff] at hm
    rcases hm with rfl|rfl|rfl|rfl
    · exact baseCorner_of_mark S C false j (.inl rfl)
    · exact baseCorner_of_mark S C true j (.inl rfl)
    · exact baseCorner_of_mark S C false j (.inr rfl)
    · exact baseCorner_of_mark S C true j (.inr rfl)
end Plate

namespace Joint.Fit.Seam
variable {F : J.Fit A B} (D : F.Seam)

include D in
theorem common_reverse (r : Bool) :
    (B.base r).polygon ∩ (A.base r).polygon = B.line F.child (level r) := by
  ext Z
  rw [Plate.Face.polygon,B.base_region,Plate.Face.polygon,A.base_region]
  constructor
  · rintro ⟨⟨P,⟨hP,he⟩,rfl⟩,⟨Q,⟨hQ,_⟩,eq⟩⟩
    exact ⟨P,⟨(F.closed hQ hP eq).2.1,he⟩,rfl⟩
  · rintro ⟨P,⟨hP,he⟩,rfl⟩
    refine ⟨⟨P,⟨hP.1,he⟩,rfl⟩,?_⟩
    obtain ⟨u,hu,h⟩ := D.tip.covers hP
    rw [he] at h
    exact ⟨D.root.atP u (level r),⟨(D.root.side hu (level_in r)).1,rfl⟩,
      (D.joint u _).trans (congrArg B.physical h.symm)⟩
end Joint.Fit.Seam

def Tree.Matched (T : Tree ι μ t) : Prop :=
  ∀ i, ∀ k : (T.plate i).Edge, ¬0 < ((T.plate i).K k).shift →
    (∃ j, ∃ a : T.edge i j, k = (T.fit i j a).parent) ∨
    (∃ j, ∃ a : T.edge j i, k = (T.fit j i a).child)

theorem Blueprint.Good.matched (g : R.Good μ η δ) (C : R.Complete) : g.tree.Matched := by
  intro i k hk
  exact C i k (mt (g.positive i k).mpr hk)

theorem Tree.neighbor_ne {i j : ι} (e : T.edge i j) : i ≠ j := by
  rintro rfl
  have h := congrArg List.length (T.path_eq i i e)
  simp at h

end SaddleShell.DividerMotion

namespace FreeNet.Distributed
open SaddleShell SaddleShell.DividerMotion Set Real
namespace DividerTree.Slabs.Actual
variable {q : ℕ} {B : Type} {μ t : ℝ} {m : B → Support q}
  {T : Tree (Panel q B) μ t} (X : Actual m T)

theorem second_face (G : T.Physical) (M : T.Matched)
    (i : Panel q B) (r : Bool) (k : (T.plate i).Edge) :
    ∃ d : X.layout.Face, X.layout.base r i ≠ d ∧
      X.polygon (X.layout.base r i) ∩ X.polygon d = (T.plate i).line k (level r) := by
  rw [X.polygon_base]
  by_cases hk : 0 < ((T.plate i).K k).shift
  · refine ⟨X.layout.strip ⟨i,k,hk⟩,by simp [Layout.base,Layout.strip],?_⟩
    rw [X.polygon_strip]
    exact Plate.strip_line r k hk
  rcases M i k hk with ⟨j,a,rfl⟩|⟨j,a,rfl⟩
  · obtain ⟨S⟩ := G.matchSide i j a
    refine ⟨X.layout.base r j,by simp [Layout.base,Tree.neighbor_ne a],?_⟩
    rw [X.polygon_base]
    exact S.common r
  obtain ⟨S⟩ := G.matchSide j i a
  refine ⟨X.layout.base r j,by simp [Layout.base,(Tree.neighbor_ne a).symm],?_⟩
  rw [X.polygon_base]
  exact S.common_reverse r

theorem three_faces (G : T.Physical) (M : T.Matched) {P : Point}
    (h : ∃ d, IsCorner (X.polygon d) P) :
    ∃ a b c : X.layout.Face, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      P ∈ X.polygon a ∧ P ∈ X.polygon b ∧ P ∈ X.polygon c := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨r,j,k,ne,hj,hk⟩ := Plate.Face.baseCorner (l := (X.unpack d).2) (G.sized _) hd
  let i := (X.unpack d).1
  obtain ⟨b,hb,eb⟩ := X.second_face G M i r j
  obtain ⟨c,hc,ec⟩ := X.second_face G M i r k
  have hbc : b ≠ c := by
    rintro rfl
    exact ne ((T.plate i).line_injective r (eb.symm.trans ec))
  rw [← eb] at hj
  rw [← ec] at hk
  exact ⟨_,b,c,hb,hc,hbc,hj.1,hj.2,hk.2⟩

theorem degree_lower (G : T.Physical) (M : T.Matched) (h0 : T.Safe 0) {P : Point}
    (h : ∃ d, IsCorner (X.polygon d) P) :
    3 ≤ {d | P ∈ X.polygon d}.ncard := by
  obtain ⟨a,b,c,ab,ac,bc,ha,hb,hc⟩ := X.three_faces G M h
  have card : ({a,b,c} : Set X.layout.Face).ncard = 3 := by
    rw [ncard_insert_of_notMem (by simp [ab,ac]) (by simp),ncard_pair bc]
  have sub : ({a,b,c} : Set X.layout.Face) ⊆ {d | P ∈ X.polygon d} := by
    rintro d (rfl|rfl|rfl)
    · exact ha
    · exact hb
    · exact hc
  exact card ▸ ncard_le_ncard sub (X.valence G h0 P).1

theorem vertex_degree (G : T.Physical) (M : T.Matched) (h0 : T.Safe 0) {P : Point}
    (h : ∃ d, IsCorner (X.polygon d) P) :
    {d | P ∈ X.polygon d}.ncard = 3 ∨ {d | P ∈ X.polygon d}.ncard = 4 := by
  have lo := X.degree_lower G M h0 h
  have hi := (X.valence G h0 P).2
  omega

theorem incident_corner (G : T.Physical) (h0 : T.Safe 0) {P : Point}
    (h : ∃ d, IsCorner (X.polygon d) P) (e : X.layout.Face) (he : P ∈ X.polygon e) :
    IsCorner (X.polygon e) P := by
  obtain ⟨d,hd⟩ := h
  by_cases ne : e = d
  · subst e
    exact hd
  refine ⟨he,?_⟩
  intro A ha B hb u hu hP
  obtain ⟨x,y⟩ := (X.proper G h0 ne).2.2 A ha B hb u hu (hP.symm ▸ ⟨he,hd.1⟩)
  exact hd.2 _ x.2 _ y.2 _ hu hP

end DividerTree.Slabs.Actual

namespace Twelve.Scheme.Launch.Track
variable {n : ℕ} {I : SingleCut.Instance n} {r D μ δ : ℝ}
    {Z : Scheme I} {S : Scale I r D} {L : Z.Launch S} (T : L.Track)
    (g : T.A.build.Good μ L.η δ)

theorem vertex_degree (h : L.σ ≤ π/3) {P : Point}
    (hp : ∃ d, IsCorner ((T.shell g).polygon d) P) :
    {d | P ∈ (T.shell g).polygon d}.ncard = 3 ∨
    {d | P ∈ (T.shell g).polygon d}.ncard = 4 :=
  (T.shell g).vertex_degree g.physical (g.matched T.A.complete) (T.folded g h) hp

#print axioms vertex_degree
#print axioms DividerTree.Slabs.Actual.incident_corner
end Twelve.Scheme.Launch.Track
end FreeNet.Distributed
