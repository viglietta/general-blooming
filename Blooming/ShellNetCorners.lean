import ShellNetPlane

namespace SaddleShell
noncomputable section
open Set

variable {ι : Type*} {H : Ports ι} {μ : ℝ} {F : Family H μ}
    {C : Cuts F} {m : Option ι} {P Q R : Point} {u p s : ℝ}

def IsCorner (V : Set Point) (R : Point) : Prop :=
  R ∈ V ∧ ∀ P ∈ V, ∀ Q ∈ V, ∀ s ∈ Ioo (0:ℝ) 1,
    mix3 P Q s = R → P = R ∧ Q = R

theorem zero_mix {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : s ∈ Ioo (0:ℝ) 1)
    (h : (1-s)*x+s*y = 0) : x = 0 ∧ y = 0 := by
  have h1 := sub_pos.mpr hs.2
  have h2 := hs.1
  have h3 := mul_nonneg h1.le hx
  have h4 := mul_nonneg h2.le hy
  exact ⟨(mul_eq_zero.mp (show (1-s)*x = 0 by linarith)).resolve_left h1.ne',
    (mul_eq_zero.mp (show s*y = 0 by linarith)).resolve_left h2.ne'⟩

theorem contact_mix {L : ι → Side} (hp : P ∈ cell L) (hq : Q ∈ cell L)
    (hs : s ∈ Ioo (0:ℝ) 1) (h : mix3 P Q s = R) (i : ι)
    (hr : (L i).slack R.1 R.2.1 R.2.2 = 0) :
    (L i).slack P.1 P.2.1 P.2.2 = 0 ∧ (L i).slack Q.1 Q.2.1 Q.2.2 = 0 := by
  apply zero_mix (hp.2 i) (hq.2 i) hs
  rw [← h] at hr
  simp only [mix3,Side.slack] at hr
  unfold Side.slack
  linarith

theorem extreme_pair {L : ι → Side} {i j : ι}
    (hp : P ∈ cell L) (hq : Q ∈ cell L)
    (hs : s ∈ Ioo (0:ℝ) 1) (h : mix3 P Q s = R)
    (hz : R.2.2 = 0 ∨ R.2.2 = 1) (hd : (L i).det (L j) ≠ 0)
    (hi : (L i).slack R.1 R.2.1 R.2.2 = 0) (hj : (L j).slack R.1 R.2.1 R.2.2 = 0) :
    P = R ∧ Q = R := by
  have h1 : P.2.2 ∈ UnitRange := hp.1
  have h2 : Q.2.2 ∈ UnitRange := hq.1
  have hm : (1-s)*P.2.2+s*Q.2.2 = R.2.2 := congrArg (fun Z : Point => Z.2.2) h
  have h0 : P.2.2 = R.2.2 ∧ Q.2.2 = R.2.2 := by
    rcases hz with hz|hz
    · rw [hz]
      exact zero_mix h1.1 h2.1 hs (hm.trans hz)
    · obtain ⟨a,b⟩ := zero_mix (sub_nonneg.mpr h1.2) (sub_nonneg.mpr h2.2) hs
        (by linarith)
      constructor <;> linarith
  obtain ⟨pa,qa⟩ := contact_mix hp hq hs h i hi
  obtain ⟨pb,qb⟩ := contact_mix hp hq hs h j hj
  rw [h0.1] at pa pb
  rw [h0.2] at qa qb
  obtain ⟨x,y⟩ := Side.unique hd (pa.trans hi.symm) (pb.trans hj.symm)
  obtain ⟨z,w⟩ := Side.unique hd (qa.trans hi.symm) (qb.trans hj.symm)
  exact ⟨Prod.ext x (Prod.ext y h0.1),Prod.ext z (Prod.ext w h0.2)⟩

theorem Model.extreme {D : Set Point} (M : Model D μ) (i : Fin (M.n+1))
    (hu : u = 0 ∨ u = 1) (hp : p = 0 ∨ p = 1)
    (hP : P ∈ cell M.K) (hQ : Q ∈ cell M.K)
    (hs : s ∈ Ioo (0:ℝ) 1)
    (he : mix3 (M.physical P) (M.physical Q) s = M.mark i u p) :
    M.physical P = M.mark i u p ∧ M.physical Q = M.mark i u p := by
  have hv : u ∈ UnitRange := by rcases hu with rfl|rfl <;> simp [UnitRange]
  have hw : p ∈ UnitRange := by rcases hp with rfl|rfl <;> simp [UnitRange]
  have hh : ∃ j, M.A.endpoint i j u := by
    rcases hu with h|h
    · exact ⟨_,.inl ⟨rfl,h⟩⟩
    · exact ⟨_,.inr ⟨rfl,h⟩⟩
  obtain ⟨j,hj⟩ := hh
  obtain ⟨hd,hb⟩ := M.A.edge_endpoint M.F hj hw
  have ha := M.A.edge_on M.F i hv hw
  have hr : mix3 P Q s = M.A.edge i u p := M.physical_inj ((M.affine P Q s).trans he)
  obtain ⟨rfl,rfl⟩ := extreme_pair (i := i) (j := j) hP hQ hs hr hp hd ha.2 hb
  exact ⟨rfl,rfl⟩

namespace Cuts
variable (C)

theorem corner_of_mark (d : Id F) (j : Fin ((F.panel d.1).n+1))
    (hu : u = 0 ∨ u = 1) (hp : p = 0 ∨ p = 1)
    (he : (F.panel d.1).mark j u p ∈ C.polygon d) :
    IsCorner (C.polygon d) ((F.panel d.1).mark j u p) := by
  refine ⟨he,?_⟩
  rintro _ ⟨a,_,rfl⟩ _ ⟨b,_,rfl⟩ s hs h
  exact (F.panel d.1).extreme j hu hp a.exterior.1 b.exterior.1 hs h

theorem base_strict {p : ℝ} (hp : p = 0 ∨ p = 1) (R : Point)
    (h : R ∈ (F.panel m).baseCorners p) :
    IsCorner (C.polygon (baseId F m p)) R := by
  have hr : R ∈ C.polygon (baseId F m p) := by
    rw [C.base_hull hp]
    exact subset_convexHull _ _ h
  rcases hp with rfl|rfl <;> simp only [baseId,ite_true,one_ne_zero,ite_false] at hr ⊢ <;>
    rcases h with ⟨j,rfl⟩|⟨j,rfl⟩
  · exact C.corner_of_mark ⟨m,.front⟩ j (.inl rfl) (.inl rfl) hr
  · exact C.corner_of_mark ⟨m,.front⟩ j (.inr rfl) (.inl rfl) hr
  · exact C.corner_of_mark ⟨m,.rear⟩ j (.inl rfl) (.inr rfl) hr
  · exact C.corner_of_mark ⟨m,.rear⟩ j (.inr rfl) (.inr rfl) hr

theorem sharp_polygon (d : Id F) :
    PlanarFace (C.polygon d) ∧ HasTriangle (C.polygon d) ∧
    ∃ V : Set Point, V.Finite ∧ C.polygon d = convexHull ℝ V ∧
      ∀ P ∈ V, IsCorner (C.polygon d) P := by
  refine ⟨C.polygon_planar d,C.polygon_spans d,?_⟩
  rcases d with ⟨m,l⟩
  cases l with
  | front =>
    have hp : (0:ℝ) = 0 ∨ (0:ℝ) = 1 := .inl rfl
    exact ⟨_,(F.panel m).baseCorners_finite 0,by simpa [baseId] using C.base_hull (m := m) hp,
      by simpa [baseId] using C.base_strict (m := m) hp⟩
  | rear =>
    have hp : (1:ℝ) = 0 ∨ (1:ℝ) = 1 := .inr rfl
    exact ⟨_,(F.panel m).baseCorners_finite 1,by simpa [baseId] using C.base_hull (m := m) hp,
      by simpa [baseId] using C.base_strict (m := m) hp⟩
  | side j hj =>
    let M := F.panel m
    let V : Set Point := {M.mark j 0 0,M.mark j 0 1,M.mark j 1 0,M.mark j 1 1}
    refine ⟨V,(((finite_singleton _).insert _).insert _).insert _,C.strip_hull j hj,?_⟩
    intro R h
    have hr : R ∈ C.polygon ⟨m,.side j hj⟩ := by
      rw [show C.polygon ⟨m,.side j hj⟩ = convexHull ℝ V from C.strip_hull j hj]
      exact subset_convexHull _ _ h
    simp only [V,mem_insert_iff,mem_singleton_iff] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact C.corner_of_mark ⟨m,.side j hj⟩ j (.inl rfl) (.inl rfl) hr
    · exact C.corner_of_mark ⟨m,.side j hj⟩ j (.inl rfl) (.inr rfl) hr
    · exact C.corner_of_mark ⟨m,.side j hj⟩ j (.inr rfl) (.inl rfl) hr
    · exact C.corner_of_mark ⟨m,.side j hj⟩ j (.inr rfl) (.inr rfl) hr

end Cuts
end
end SaddleShell
