import ShellNetDegree
import Mathlib.Analysis.Convex.Hull

namespace SaddleShell
noncomputable section
open Set

variable {ι : Type*} {H : Ports ι} {μ : ℝ} {F : Family H μ}
    {C : Cuts F} {i : ι} {m n : Option ι} {R P Q : Point}

theorem mix_in {V : Set Point} (h : Convex ℝ V) (hp : P ∈ V) (hq : Q ∈ V)
    {s : ℝ} (hs : s ∈ UnitRange) : mix3 P Q s ∈ V :=
  h hp hq (sub_nonneg.mpr hs.2) hs.1 (by ring)

namespace Model
variable {D : Set Point} (M : Model D μ)

theorem affine (P Q : Point) (u : ℝ) :
    M.physical (mix3 P Q u) = mix3 (M.physical P) (M.physical Q) u := by
  unfold physical
  rw [← M.E.affine]
  apply congrArg M.E.f
  simp only [mix3,placed,Prod.mk.injEq]
  exact ⟨trivial,trivial,by ring⟩

def baseCorners (p : ℝ) : Set Point :=
  range (fun j => M.mark j 0 p) ∪ range (fun j => M.mark j 1 p)

theorem baseCorners_finite (p : ℝ) : (M.baseCorners p).Finite :=
  (finite_range _).union (finite_range _)

theorem edge_in_hull (j : Fin (M.n+1)) {u : ℝ} (hu : u ∈ UnitRange) (p : ℝ) :
    M.mark j u p ∈ convexHull ℝ (M.baseCorners p) := by
  rw [M.mark_linear]
  exact mix_in (convex_convexHull _ _)
    (subset_convexHull ℝ (M.baseCorners p) (show M.mark j 0 p ∈ M.baseCorners p from Or.inl ⟨j,rfl⟩))
    (subset_convexHull ℝ (M.baseCorners p) (show M.mark j 1 p ∈ M.baseCorners p from Or.inr ⟨j,rfl⟩)) hu

theorem center_in_hull (p : ℝ) :
    M.physical ((M.F.fan M.A 0).X p,(M.F.fan M.A 0).Y p,p) ∈
      convexHull ℝ (M.baseCorners p) := by
  let A := M.A
  let E := A.edge 0 (1/2) p
  let G := A.edge (A.left 0) (1/2) p
  have he : ((M.F.fan M.A 0).X p,(M.F.fan M.A 0).Y p,p) = mix3 E G (1/2) := by
    change ((E.1+G.1)/2,(E.2.1+G.2.1)/2,p) = mix3 E G (1/2)
    have h1 : E.2.2 = p := rfl
    have h2 : G.2.2 = p := rfl
    simp only [mix3,Prod.mk.injEq,h1,h2]
    exact ⟨by ring,by ring,by ring⟩
  rw [he,M.affine]
  have h : (1/2:ℝ) ∈ UnitRange := ⟨by norm_num,by norm_num⟩
  exact mix_in (convex_convexHull _ _) (M.edge_in_hull 0 h p)
    (M.edge_in_hull (A.left 0) h p) h

theorem slice_hull (hp : P ∈ cell M.K) :
    M.physical P ∈ convexHull ℝ (M.baseCorners P.2.2) := by
  let G := M.F.fan M.A 0
  obtain ⟨Z,hz,s,hs,rfl⟩ := G.span_surjective hp
  obtain ⟨j,u,hu,he⟩ := (M.A.rim M.F).full Z hz
  have hh : M.physical Z ∈ convexHull ℝ (M.baseCorners Z.2.2) :=
    (congrArg (fun X => M.physical X) he) ▸ M.edge_in_hull j hu Z.2.2
  have hx : G.span Z s = mix3 (G.X Z.2.2,G.Y Z.2.2,Z.2.2) Z s := by
    simp only [Frame.span,mix3,Prod.mk.injEq]
    exact ⟨trivial,trivial,by ring⟩
  change M.physical (G.span Z s) ∈ convexHull ℝ (M.baseCorners Z.2.2)
  rw [hx,M.affine]
  exact mix_in (convex_convexHull _ _) (M.center_in_hull _) hh hs

end Model

namespace Cuts
variable (C)

def region : ∀ {m}, Label F m → Set Point
  | m,.front => {P | P ∈ cell (F.panel m).K ∧ P.2.2 = 0}
  | m,.rear => {P | P ∈ cell (F.panel m).K ∧ P.2.2 = 1}
  | m,.side j _ => {P | OnSide (F.panel m).K j P.1 P.2.1 P.2.2}

theorem lies_iff (l : Label F m) :
    C.Lies R ⟨m,l⟩ ↔ ∃ P ∈ region l, (F.panel m).physical P = R := by
  constructor
  · rintro ⟨a,h,he⟩
    refine ⟨a.pos,?_,he⟩
    cases l with
    | front => exact ⟨a.exterior.1,h.2⟩
    | rear => exact ⟨a.exterior.1,h.2⟩
    | side j hj => exact h.1
  · rintro ⟨X,hx,rfl⟩
    cases l with
    | front =>
      obtain ⟨a,ha,rfl⟩ := C.front_mark (m := m) (P := X) hx.1 hx.2
      exact ⟨a,ha,rfl⟩
    | rear =>
      obtain ⟨a,ha,rfl⟩ := C.rear_mark (m := m) (P := X) hx.1 hx.2
      exact ⟨a,ha,rfl⟩
    | side j hj =>
      obtain ⟨a,ha,rfl⟩ := C.side_mark j hj (P := X) hx
      exact ⟨a,ha,rfl⟩

theorem region_convex (l : Label F m) : Convex ℝ (region l) := by
  intro P hp Q hq a b ha hb he
  have hc : P ∈ cell (F.panel m).K := by cases l <;> exact hp.1
  have hd : Q ∈ cell (F.panel m).K := by cases l <;> exact hq.1
  have hm := cell_convex _ hc hd ha hb he
  have hz : (a • P+b • Q).2.2 = a*P.2.2+b*Q.2.2 := rfl
  cases l with
  | front =>
    exact ⟨hm,by rw [hz,show P.2.2 = 0 from hp.2,show Q.2.2 = 0 from hq.2]; ring⟩
  | rear =>
    exact ⟨hm,by rw [hz,show P.2.2 = 1 from hp.2,show Q.2.2 = 1 from hq.2]; linarith⟩
  | side j _ =>
    let I := (F.panel m).K j
    have hp' : I.slack P.1 P.2.1 P.2.2 = 0 := hp.2
    have hq' : I.slack Q.1 Q.2.1 Q.2.2 = 0 := hq.2
    refine ⟨hm,?_⟩
    change I.slack (a*P.1+b*Q.1) (a*P.2.1+b*Q.2.1) (a*P.2.2+b*Q.2.2) = 0
    unfold Side.slack at *
    linear_combination a*hp'+b*hq'-I.h*he

def polygon (d : Id F) := {R | C.Lies R d}

theorem polygon_convex (d : Id F) : Convex ℝ (C.polygon d) := by
  rcases d with ⟨m,l⟩
  intro P hp Q hq a b ha hb he
  obtain ⟨X,hx,rfl⟩ := (C.lies_iff l).mp hp
  obtain ⟨Y,hy,rfl⟩ := (C.lies_iff l).mp hq
  apply (C.lies_iff l).mpr
  refine ⟨mix3 X Y b,mix_in (region_convex l) hx hy ⟨hb,by linarith⟩,?_⟩
  rw [(F.panel m).affine]
  unfold mix3
  rw [show 1-b = a by linarith]
  rfl

theorem base_hull {p : ℝ} (hp : p = 0 ∨ p = 1) :
    C.polygon (baseId F m p) = convexHull ℝ ((F.panel m).baseCorners p) := by
  let M := F.panel m
  have hh : p ∈ UnitRange := by rcases hp with rfl|rfl <;> simp [UnitRange]
  apply Subset.antisymm
  · intro R h
    obtain ⟨P,hp',he,rfl⟩ := (C.base_lies hp).mp h
    have hv := M.slice_hull hp'
    rw [he] at hv
    exact hv
  · apply convexHull_min _ (C.polygon_convex _)
    rintro R (⟨j,rfl⟩|⟨j,rfl⟩)
    · exact (C.base_lies hp).mpr ⟨M.A.edge j 0 p,
        (M.A.edge_on M.F j ⟨le_rfl,zero_le_one⟩ hh).1,rfl,rfl⟩
    · exact (C.base_lies hp).mpr ⟨M.A.edge j 1 p,
        (M.A.edge_on M.F j ⟨zero_le_one,le_rfl⟩ hh).1,rfl,rfl⟩

theorem strip_hull (j : Fin ((F.panel m).n+1)) (hj : ¬ F.joinedSide m j) :
    let M := F.panel m
    C.polygon ⟨m,.side j hj⟩ =
      convexHull ℝ {M.mark j 0 0,M.mark j 0 1,M.mark j 1 0,M.mark j 1 1} := by
  let M := F.panel m
  let V : Set Point := {M.mark j 0 0,M.mark j 0 1,M.mark j 1 0,M.mark j 1 1}
  change _ = convexHull ℝ V
  have hc : ∀ u p, u ∈ UnitRange → p ∈ UnitRange →
      M.mark j u p ∈ C.polygon ⟨m,.side j hj⟩ := by
    intro u p hu hp
    exact (C.lies_iff _).mpr ⟨M.A.edge j u p,M.A.edge_on M.F j hu hp,rfl⟩
  apply Subset.antisymm
  · intro R h
    obtain ⟨P,hp,rfl⟩ := (C.lies_iff _).mp h
    have hs : OnSide M.K j P.1 P.2.1 P.2.2 := hp
    obtain ⟨s,h1,h2⟩ := M.on_edge j hs
    have hx : M.physical P = M.mark j s P.2.2 := congrArg M.physical h2
    rw [hx,M.bilinear]
    have hh := convex_convexHull ℝ V
    have ha : M.mark j 0 0 ∈ convexHull ℝ V := subset_convexHull _ V (by simp [V])
    have hb : M.mark j 0 1 ∈ convexHull ℝ V := subset_convexHull _ V (by simp [V])
    have hd : M.mark j 1 0 ∈ convexHull ℝ V := subset_convexHull _ V (by simp [V])
    have he : M.mark j 1 1 ∈ convexHull ℝ V := subset_convexHull _ V (by simp [V])
    exact mix_in hh (mix_in hh ha hb hs.1.1) (mix_in hh hd he hs.1.1) h1
  · apply convexHull_min _ (C.polygon_convex _)
    intro R hr
    have h0 : (0:ℝ) ∈ UnitRange := ⟨le_rfl,zero_le_one⟩
    have h1 : (1:ℝ) ∈ UnitRange := ⟨zero_le_one,le_rfl⟩
    simp only [V,mem_insert_iff,mem_singleton_iff] at hr
    rcases hr with rfl|rfl|rfl|rfl
    · exact hc _ _ h0 h0
    · exact hc _ _ h0 h1
    · exact hc _ _ h1 h0
    · exact hc _ _ h1 h1

theorem finite_hull (d : Id F) :
    ∃ V : Set Point, V.Finite ∧ C.polygon d = convexHull ℝ V := by
  rcases d with ⟨m,l⟩
  cases l with
  | front =>
    exact ⟨_,(F.panel m).baseCorners_finite 0,
      by simpa [baseId] using C.base_hull (m := m) (p := 0) (.inl rfl)⟩
  | rear =>
    exact ⟨_,(F.panel m).baseCorners_finite 1,
      by simpa [baseId] using C.base_hull (m := m) (p := 1) (.inr rfl)⟩
  | side j hj =>
    exact ⟨_,(((finite_singleton _).insert _).insert _).insert _,C.strip_hull j hj⟩

theorem finite_labels [Finite ι] : Finite (Id F) := by
  have inst : ∀ m, Finite (Label F m) := by
    intro m
    let encode : Label F m → Option (Option (Fin ((F.panel m).n+1))) :=
      fun l => match l with
      | .front => none
      | .rear => some none
      | .side j _ => some (some j)
    apply Finite.of_injective encode
    intro a b he
    cases a <;> cases b <;> simp [encode] at he ⊢
    exact he
  infer_instance

end Cuts
end
end SaddleShell
