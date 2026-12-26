import ShellNetPolygons

namespace SaddleShell
noncomputable section
open Set

variable {ι : Type*} {H : Ports ι} {μ : ℝ} {F : Family H μ}
    {C : Cuts F} {m : Option ι} {P Q R : Point}

def PlanarFace (U : Set Point) : Prop :=
  ∃ X Y : Point, X ≠ Y ∧ ∀ Z ∈ U, sqDist Z X = sqDist Z Y

def HasTriangle (U : Set Point) : Prop :=
  ∃ X ∈ U, ∃ Y ∈ U, ∃ Z ∈ U, X ≠ Y ∧ ∀ r : ℝ, Z ≠ mix3 X Y r

theorem Placement.bisector (E : Placement) {U : Set Point} {a b c d : ℝ}
    (hn : 0 < a^2+b^2+c^2) (X : Point)
    (hx : a*X.1+b*X.2.1+c*X.2.2 = d)
    (hu : ∀ Z ∈ U, ∃ Q, E.f Q = Z ∧ a*Q.1+b*Q.2.1+c*Q.2.2 = d) :
    PlanarFace U := by
  refine ⟨E.f (X.1+a,X.2.1+b,X.2.2+c),E.f (X.1-a,X.2.1-b,X.2.2-c),?_,?_⟩
  · intro h
    have hh := E.injective h
    simp only [Prod.mk.injEq] at hh
    have h1 : a = 0 := by linarith [hh.1]
    have h2 : b = 0 := by linarith [hh.2.1]
    have h3 : c = 0 := by linarith [hh.2.2]
    norm_num [h1,h2,h3] at hn
  · intro Z hz
    obtain ⟨Q,rfl,hq⟩ := hu Z hz
    rw [E.rigid,E.rigid]
    simp only [sqDist]
    linarith

namespace Cuts
variable (C)

theorem local_triangle (l : Label F m) : HasTriangle (region l) →
    HasTriangle (C.polygon ⟨m,l⟩) := by
  let M := F.panel m
  rintro ⟨X,hx,Y,hy,Z,hz,hne,h⟩
  have hh : ∀ P ∈ region l, M.physical P ∈ C.polygon ⟨m,l⟩ := fun P hp =>
    (C.lies_iff _).mpr ⟨P,hp,rfl⟩
  exact ⟨_,hh X hx,_,hh Y hy,_,hh Z hz,fun he => hne (M.physical_inj he),
    fun r he => h r (M.physical_inj (he.trans (M.affine X Y r).symm))⟩

theorem base_triangle {D : Set Point} (M : Model D μ) {p : ℝ} (hp : p ∈ UnitRange) :
    HasTriangle {P | P ∈ cell M.K ∧ P.2.2 = p} := by
  let j : Fin (M.n+1) := 0
  let G := M.F.fan M.A j
  let Z : Point := (G.X p,G.Y p,p)
  have hz : Z ∈ cell M.K := ⟨hp,fun k => (G.inside k p hp).le⟩
  have ha := M.A.edge_on M.F j (show (0:ℝ) ∈ UnitRange from ⟨le_rfl,zero_le_one⟩) hp
  have hb := M.A.edge_on M.F j (show (1:ℝ) ∈ UnitRange from ⟨zero_le_one,le_rfl⟩) hp
  refine ⟨M.A.edge j 0 p,⟨ha.1,rfl⟩,M.A.edge j 1 p,⟨hb.1,rfl⟩,Z,⟨hz,rfl⟩,
    fun he => zero_ne_one (M.A.edge_inj M.F j hp he),?_⟩
  intro r he
  have hh : 0 < (M.K j).slack Z.1 Z.2.1 p := G.inside j p hp
  rw [he] at hh
  simp only [mix3] at hh
  have h1 := ha.2
  have h2 := hb.2
  unfold Side.slack at hh h1 h2
  linarith [congrArg (fun t => (1-r)*t) h1,congrArg (fun t => r*t) h2]

theorem polygon_spans (d : Id F) : HasTriangle (C.polygon d) := by
  rcases d with ⟨m,l⟩
  apply C.local_triangle
  have h0 : (0:ℝ) ∈ UnitRange := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ) ∈ UnitRange := ⟨zero_le_one,le_rfl⟩
  let M := F.panel m
  cases l with
  | front => exact base_triangle M h0
  | rear => exact base_triangle M h1
  | side j hj =>
    refine ⟨M.A.edge j 0 0,M.A.edge_on M.F j h0 h0,
      M.A.edge j 1 0,M.A.edge_on M.F j h1 h0,
      M.A.edge j 0 1,M.A.edge_on M.F j h0 h1,
      fun he => zero_ne_one (M.A.edge_inj M.F j h0 he),?_⟩
    intro r he
    have hh := congrArg (fun Z : Point => Z.2.2) he
    simp [mix3,Corners.edge] at hh

theorem polygon_planar (d : Id F) : PlanarFace (C.polygon d) := by
  rcases d with ⟨m,l⟩
  let M := F.panel m
  cases l with
  | front =>
    refine M.E.bisector (a := 0) (b := 0) (c := 1) (d := 0)
      (by norm_num) (0,0,0) (by simp) ?_
    intro Z hz
    obtain ⟨P,hp,rfl⟩ := (C.lies_iff _).mp hz
    exact ⟨placed M.t P,rfl,by simp [placed,show P.2.2 = 0 from hp.2]⟩
  | rear =>
    refine M.E.bisector (a := 0) (b := 0) (c := 1) (d := M.t)
      (by norm_num) (0,0,M.t) (by simp) ?_
    intro Z hz
    obtain ⟨P,hp,rfl⟩ := (C.lies_iff _).mp hz
    exact ⟨placed M.t P,rfl,by simp [placed,show P.2.2 = 1 from hp.2]⟩
  | side j hj =>
    let I := M.K j
    have hh : 0 < (I.a*M.t)^2+(I.b*M.t)^2+(-I.shift)^2 := by
      have ht := M.positive
      linarith [congrArg (fun x => x*M.t^2) I.unit,sq_pos_of_pos ht,sq_nonneg I.shift]
    refine M.E.bisector (d := I.h*M.t) hh (I.h*I.a,I.h*I.b,0) ?_ ?_
    · simp only
      linear_combination I.h*M.t*I.unit
    · intro Z hz
      obtain ⟨P,hp,rfl⟩ := (C.lies_iff _).mp hz
      have he : I.slack P.1 P.2.1 P.2.2 = 0 := hp.2
      unfold Side.slack at he
      exact ⟨placed M.t P,rfl,by simp only [placed]; linear_combination -M.t*he⟩

end Cuts
end
end SaddleShell
