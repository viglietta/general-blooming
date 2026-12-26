import FiniteDrawing

noncomputable section
namespace FiniteDrawing.Corner
open SaddleShell Set

abbrev Row := Finset (Point × Point)
abbrev Time := Icc (0:ℝ) 4

variable {s : Row}
def region (s : Row) := convexHull ℝ (Prod.fst '' (↑s : Set (Point × Point)))

theorem vertex (j : ↥s) : j.val.1 ∈ region s :=
  subset_convexHull ℝ _ ⟨j.val,j.property,rfl⟩

def Lift (y : ↥s → Point) (P X : Point) :=
  ∀ j, sqDist X (y j) = sqDist P j.val.1

def Rigid (y : ↥s → Point) :=
  ∀ j k, sqDist (y j) (y k) = sqDist j.val.1 k.val.1

def Strong (y : ↥s → Point) (P X : Point) :=
  ∀ Q Y, Lift y Q Y → sqDist Y X = sqDist Q P

theorem symmetry (x y : Point) : sqDist x y = sqDist y x := by
  unfold sqDist
  ring

variable {y : ↥s → Point} {P Q X Y : Point}

theorem Strong.lift (h : Strong y P X) (r : Rigid y) : Lift y P X := by
  intro j
  rw [symmetry X,symmetry P]
  exact h _ _ (r j)

theorem Strong.mix (r : Rigid y) (hp : Strong y P X) (hq : Strong y Q Y)
    {a b : ℝ} (h : a+b=1) :
    Strong y (a • P + b • Q) (a • X + b • Y) := by
  intro R Z e
  rw [variance _ _ _ h,variance P Q _ h,hp _ _ e,hq _ _ e,hq _ _ (hp.lift r)]

theorem trajectory (q : ℝ → ↥s → Point) (c : ∀ j, Continuous (fun t => q t j))
    (r : ∀ t ∈ Time, Rigid (q t)) (hp : P ∈ region s) :
    ∃ f : ℝ → Point, Continuous f ∧ ∀ t ∈ Time, Strong (q t) P (f t) := by
  let u := {R : Point | ∃ f : ℝ → Point, Continuous f ∧ ∀ t ∈ Time, Strong (q t) R (f t)}
  have sub : Prod.fst '' (↑s : Set (Point × Point)) ⊆ u := by
    rintro _ ⟨v,hv,rfl⟩
    let j : ↥s := ⟨v,hv⟩
    exact ⟨_,c j,fun _ _ _ _ h => h j⟩
  have cv : Convex ℝ u := by
    rintro A ⟨f,hf,ef⟩ B ⟨g,hg,eg⟩ a b _ _ h
    exact ⟨fun t => a • f t + b • g t, by fun_prop,
      fun t ht => (ef t ht).mix (r t ht) (eg t ht) h⟩
  exact convexHull_min sub cv hp

theorem Strong.unique (h : Strong y P X) (k : Lift y P Y) : Y = X :=
  equal ((h _ _ k).trans (by simp [sqDist]))

theorem Lift.strong (r : Rigid y) (hp : P ∈ region s) (h : Lift y P X) :
    Strong y P X := by
  obtain ⟨f,_,e⟩ := trajectory (fun _ => y) (fun _ => continuous_const) (fun _ _ => r) hp
  have k := e 0 ⟨le_rfl,by norm_num⟩
  rw [k.unique h]
  exact k

theorem Lift.distance (r : Rigid y) (hp : P ∈ region s) (h : Lift y P X)
    (k : Lift y Q Y) : sqDist Y X = sqDist Q P :=
  (h.strong r hp) _ _ k

theorem Lift.unique (r : Rigid y) (hp : P ∈ region s) (h : Lift y P X)
    (k : Lift y P Y) : Y = X :=
  (h.strong r hp).unique k

#print axioms trajectory
#print axioms Lift.distance
end FiniteDrawing.Corner
