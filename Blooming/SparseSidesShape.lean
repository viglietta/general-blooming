import FiniteDrawingCost

noncomputable section
namespace SaddleShell.SparseSides
open Set FiniteDrawing
open scoped Classical

variable {ι : Type} {H : Ports ι} {μ : ℝ} {F : Family H μ} {m : Option ι}

theorem extremal_mem {S : Set Point} {R : Point}
    (h : IsCorner (convexHull ℝ S) R) : R ∈ S := by
  by_contra hh
  let T := {P | P ∈ convexHull ℝ S ∧ P ≠ R}
  have hs : S ⊆ T := fun P hp => ⟨subset_convexHull ℝ _ hp, by rintro rfl; exact hh hp⟩
  have cv : Convex ℝ T := by
    rintro P ⟨hp,hn⟩ Q ⟨hq,hq'⟩ a b ha hb he
    refine ⟨convex_convexHull ℝ S hp hq ha hb he,?_⟩
    rcases ha.eq_or_lt with ha|ha
    · simpa [←ha,show b = 1 by linarith] using hq'
    rcases hb.eq_or_lt with hb|hb
    · simpa [←hb,show a = 1 by linarith] using hn
    intro eq
    rw [show a = 1-b by linarith] at eq
    exact hn (h.2 P hp Q hq b ⟨hb,by linarith⟩ eq).1
  exact (convexHull_min hs cv h.1).2 rfl

theorem corners (C : Cuts F) (d : Cuts.Id F) :
    {P | IsCorner (C.polygon d) P} = (↑(tips d) : Set Point) := by
  ext P
  change IsCorner (C.polygon d) P ↔ P ∈ tips d
  constructor
  · rw [← tip_hull C d]
    exact fun h => extremal_mem h
  · intro hp
    obtain ⟨j,u,p,hu,hp',rfl⟩ := tip_coords hp
    exact C.corner_of_mark d j hu hp' (tip_in C hp)

def Trapezoid (S : Set Point) : Prop :=
  PlanarFace S ∧ HasTriangle S ∧
  ∃ A B C D : Point, A ≠ B ∧ C ≠ D ∧
    (∀ u v : ℝ, mix3 A B u ≠ mix3 C D v) ∧
    S = convexHull ℝ {A,C,B,D} ∧
    {P | IsCorner S P} = {A,C,B,D}

def IsSide (d : Cuts.Id F) : Prop :=
  match d with
  | ⟨_,.side _ _⟩ => True
  | _ => False

variable (C : Cuts F)

theorem side (d : Cuts.Id F) (hd : IsSide d) : Trapezoid (C.polygon d) := by
  rcases d with ⟨m,l⟩
  cases l with
  | front | rear => exact False.elim hd
  | side j hj =>
    let M := F.panel m
    refine ⟨C.polygon_planar _,C.polygon_spans _,M.mark j 0 0,M.mark j 1 0,
      M.mark j 0 1,M.mark j 1 1,?_,?_,?_,C.strip_hull j hj,?_⟩
    · exact fun h => zero_ne_one (M.mark_injective j ⟨le_rfl,zero_le_one⟩ h)
    · exact fun h => zero_ne_one (M.mark_injective j ⟨zero_le_one,le_rfl⟩ h)
    · intro u v eq
      rw [← M.mark_linear,← M.mark_linear] at eq
      exact zero_ne_one (show (0:ℝ) = 1 from congrArg (fun p : Point => p.2.2) (M.physical_inj eq))
    · rw [corners]
      simp [tips,M]

theorem four {S : Set Point} (h : Trapezoid S) : {P | IsCorner S P}.ncard = 4 := by
  obtain ⟨_,_,A,B,C,D,h1,h2,h3,_,he⟩ := h
  have h4 : A ≠ C := by simpa [mix3] using h3 0 0
  have h5 : A ≠ D := by simpa [mix3] using h3 0 1
  have h6 : B ≠ C := by simpa [mix3] using h3 1 0
  have h7 : B ≠ D := by simpa [mix3] using h3 1 1
  rw [he]
  simp [Set.ncard_insert_of_notMem,h1,h2,h4,h5,h6.symm,h7]

#print axioms side
#print axioms four
end SaddleShell.SparseSides
