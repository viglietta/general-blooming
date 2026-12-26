import DividerMotionTree
import ShellLanding

noncomputable section
namespace SaddleShell.DividerMotion
open Real Set
variable {μ t : ℝ} {A B : Plate μ t} {J : Joint}

theorem height_formula {f : Point → Point} (h : ∀ P Q, sqDist (f P) (f Q) = sqDist P Q)
    {U V : Point} (h0 : (f U).2.1 = 0) (h1 : (f V).2.1 = 1)
    (hd : sqDist U V = 1) (P : Point) :
    2*(f P).2.1 = sqDist P U - sqDist P V + 1 := by
  rw [← h] at hd
  rw [← h,← h P V]
  unfold sqDist at hd ⊢
  rw [h0,h1] at hd ⊢
  have hx : (f U).1 = (f V).1 := by nlinarith [sq_nonneg ((f U).2.2-(f V).2.2)]
  have hz : (f U).2.2 = (f V).2.2 := by nlinarith [sq_nonneg ((f U).1-(f V).1)]
  rw [hx,hz]
  ring

theorem shared_height {f g : Point → Point} (E : Placement)
    (hf : ∀ P Q, sqDist (f P) (f Q) = sqDist P Q)
    (hg : ∀ P Q, sqDist (g P) (g Q) = sqDist P Q)
    (hs : ∀ P, (f (E.f P)).2.1 = P.2.2) (ht : ∀ P, (g (E.f P)).2.1 = P.2.2)
    (P : Point) : (f P).2.1 = (g P).2.1 := by
  have hd : sqDist (E.f (0,0,0)) (E.f (0,0,1)) = 1 := by
    rw [E.rigid]
    norm_num [sqDist]
  linarith [height_formula hf (hs (0,0,0)) (hs (0,0,1)) hd P,
    height_formula hg (ht (0,0,0)) (ht (0,0,1)) hd P]

include A in
theorem flat_child (F : J.Fit A B) (rear : Bool) (P : Point) :
    (J.frame (J.rotate t rear 1 (B.E.f P))).2.1 = P.2.2 := by
  have h := F.right P
  have hx : (J.frame (B.E.f P)).1 =
      (sectionAt (B.K F.child) P).1*cos J.start+P.2.2*sin J.start := congrArg Prod.fst h
  have hy : (J.frame (B.E.f P)).2.1 =
      (sectionAt (B.K F.child) P).1*sin J.start-P.2.2*cos J.start := congrArg Prod.snd h
  rw [Joint.rotate,Homeomorph.apply_symm_apply,J.finish]
  simp only [turn,hx,hy,sin_pi_sub,cos_pi_sub,Joint.dx,Joint.dy]
  cases rear
  · simp only [Bool.false_eq_true,ite_false]
    linear_combination P.2.2 * sin_sq_add_cos_sq J.start
  · simp only [ite_true]
    have hs := congrArg Prod.snd (J.initial.miter t)
    change inset J.start t t * sin J.start - t * cos J.start = t at hs
    linear_combination P.2.2 * sin_sq_add_cos_sq J.start - hs

namespace Tree
variable {ι : Type*} {T : Tree ι μ t} {i : ι}

structure Bridge (T : Tree ι μ t) where
  edge : (T.plate T.hub).Edge
  fixed : (T.plate T.hub).fixed = some edge
  equal : ∀ k, 0 < ((T.plate T.hub).K k).shift →
    ((T.plate T.hub).K k).shift = ((T.plate T.hub).K edge).shift
  frame : Point ≃ₜ Point
  rigid : ∀ P Q, sqDist (frame P) (frame Q) = sqDist P Q
  root : ∀ P, frame ((T.plate T.hub).E.f P) =
    bridgeCoordinates ((T.plate T.hub).K edge) P
  far : ∀ i, i ≠ T.hub → ∀ P ∈ (T.plate i).front,
    (frame (T.frontAt 1 i P)).1 ≤ -T.η

namespace Bridge
variable (D : Bridge T)

theorem level (rear : Bool) (i : ι) (P : Point) :
    (D.frame (run t rear 1 (T.path i) ((T.plate i).E.f P))).2.1 = P.2.2 := by
  suffices ∀ n, ∀ i, (T.path i).length ≤ n → ∀ P,
      (D.frame (run t rear 1 (T.path i) ((T.plate i).E.f P))).2.1 = P.2.2 from
    this _ i le_rfl P
  intro n
  induction n with
  | zero =>
    intro i hi P
    by_cases he : i = T.hub
    · subst i
      rw [T.root,run,D.root]
      rfl
    obtain ⟨j,hj⟩ := T.parent i he
    rw [T.path_eq _ _ hj,List.length_cons] at hi
    omega
  | succ n ih =>
    intro i hi P
    by_cases he : i = T.hub
    · subst i
      rw [T.root,run,D.root]
      rfl
    obtain ⟨j,hj⟩ := T.parent i he
    rw [T.path_eq _ _ hj,List.length_cons] at hi
    have F := T.fit _ _ hj
    let f := fun X => D.frame (run t rear 1 (T.path j) X)
    have hr : ∀ X Y, sqDist (f X) (f Y) = sqDist X Y := by
      intro X Y
      unfold f
      exact (D.rigid _ _).trans (run_rigid _ _ _ _ _ _)
    have hy : ∀ X, ((T.joint i).frame ((T.plate j).E.f X)).2.1 = X.2.2 :=
      fun X => congrArg Prod.snd (F.left X)
    rw [T.path_eq _ _ hj,run]
    exact (shared_height (T.plate j).E hr (T.joint i).rigid (ih j (by omega)) hy _).trans
      (flat_child F rear P)

abbrev line := (T.plate T.hub).K D.edge
theorem positive : 0 < D.line.shift := ((T.plate T.hub).legal _ D.fixed).1

def coord (p : (T.plate i).Mark) : Point := D.frame (T.carry 1 p)

theorem height (p : (T.plate i).Mark) : (D.coord p).2.1 = p.height :=
  D.level p.rear i (p.localAt 0)

theorem root_coord (p : (T.plate T.hub).Mark) :
    D.coord p = bridgeCoordinates D.line (p.localAt 0) := by
  rw [coord,T.fixed_hub]
  exact D.root _

theorem away (h : T.Safe 1) (hi : i ≠ T.hub) (p : (T.plate i).Mark) :
    (D.coord p).1 < 0 := by
  obtain ⟨P,hP,hs⟩ := T.tube h p
  have hh := D.far i hi P hP
  rw [← D.rigid] at hs
  have hr := radius_pos (T.plate i).F.small.1
  have hη : 20*radius μ < T.η := by
    have ht := (scale_tube (T.plate i).F.small T.far).1
    rw [mul_div_assoc] at ht
    unfold radius at *
    linarith
  let X := D.coord p
  let Y := D.frame (T.frontAt 1 i P)
  change sqDist X Y ≤ _ at hs
  change Y.1 ≤ _ at hh
  change X.1 < 0
  unfold sqDist at hs
  have hx : X.1-Y.1 ≤ 20*radius μ := by
    nlinarith [sq_nonneg (X.2.1-Y.2.1),sq_nonneg (X.2.2-Y.2.2)]
  linarith

end Bridge
end Tree
#print axioms Tree.Bridge.level
#print axioms Tree.Bridge.away
end SaddleShell.DividerMotion
