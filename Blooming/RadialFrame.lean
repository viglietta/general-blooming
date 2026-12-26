import WholeFrame
noncomputable section
namespace FreeNet
open SaddleKin Real SaddleShell
variable {E V : Type} [Fintype E] [Fintype V]

def baseAngle (i : Pin E V) := (side i).opening (sc E V) (ix i) 0

def theta (i : Pin E V) (r : ℝ) := 2*arctan (√(sq ((rig E V).dir i))*r)

theorem incl_eq (x : Pin E V → ℝ) (i : Pin E V) :
    incl x i = baseAngle i + theta i (x i) := by
  have eq : (rig E V).dir i = (side i).Dvec (sc E V) (ix i) := by cases i <;> rfl
  simp only [incl,baseAngle,theta,eq,SaddleKin.Side.opening,angle,mul_zero,arctan_zero]
  ring

theorem read_radial (x : Pin E V → ℝ) (i : Pin E V) :
    extract ((rig E V).dir i) (baseAngle i) (radial (incl x i) 1 0) = asSpin x i := by
  let d := (rig E V).dir i
  have h : 0 < sq d := axis_pos i
  have ⟨hc,hs⟩ := turn_phase d (x i) h
  change cos (theta i (x i)) = 1-sq d*B d (x i) at hc
  change sin (theta i (x i)) = √(sq d)*U d (x i) at hs
  change extract d _ _ = (U d (x i),B d (x i))
  simp only [extract, radial,one_mul,Prod.mk.injEq]
  rw [← sin_sub,← cos_sub,incl_eq,add_sub_cancel_left,hs,hc]
  constructor <;> field_simp
  ring

theorem radial_turn (a b r z : ℝ) :
    SaddleShell.turn 0 0 a (radial b r z) = radial (b+a) r z := by
  simp only [SaddleShell.turn,radial,cos_add,sin_add,Prod.mk.injEq]
  refine ⟨?_,?_,trivial⟩ <;> ring

theorem inverse_turn (a : ℝ) (P : Point) :
    SaddleShell.turn 0 0 (-a) (SaddleShell.turn 0 0 a P) = P := by
  rw [SaddleKin.Frame.compose,add_neg_cancel]
  simp [SaddleShell.turn]

theorem base_of_start (x : Pin E V → ℝ) (i : Pin E V) (y z r t : ℝ)
    (h : (axisFrame i).basis (coords (moved (asSpin x) i y z)) = radial (incl x i) r t) :
    (axisFrame i).basis (coords (original i y z)) = radial (baseAngle i) r t := by
  have ⟨hc,hs⟩ := turn_phase _ (x i) (axis_pos i)
  have e (P : Point) : circleMap ((rig E V).dir i) (asSpin x i) P =
      SaddleShell.turn 0 0 (theta i (x i)) P := by
    simp only [theta,SaddleShell.turn,hc,hs,circleMap,C,asSpin,Prod.mk.injEq]
    refine ⟨?_,?_,trivial⟩ <;> ring
  rw [whole_frame,e] at h
  rw [← inverse_turn (theta i (x i)) ((axisFrame i).basis (coords (original i y z))),
    h,radial_turn,incl_eq,add_neg_cancel_right]

theorem initial_radial {G : Network E V} {j₀ : V} {a : E → Bool}
    {H : Ports (Pin E V)} {μ : ℝ} {F : Family H μ} {C : Cuts F}
    (B : Fitted G j₀ a C) (i : Pin E V) (y z : ℝ) (h : (y,z) ∈ onLeaf G j₀ i) :
    ∃ r t, (axisFrame i).basis (coords (original i y z)) = radial (baseAngle i) r t ∧
      (axisFrame i).basis (coords (moved ((rig E V).angles (G.start a)) i y z)) =
        radial (F.φ i) r t := by
  let P := coords (moved ((rig E V).angles (G.start a)) i y z)
  have hp : P ∈ (F.panel (some i)).front := by
    rw [B.fronts]
    exact ⟨(y,z),h,rfl⟩
  obtain ⟨q,⟨_,hq⟩,eq⟩ := hp
  let R := (sectionAt ((F.panel (some i)).K (F.blade i))
      (SaddleShell.placed (F.panel (some i)).t q)).1
  have hl : F.proj i P = (R*cos (F.φ i),R*sin (F.φ i)) := by
    rw [← eq,Model.physical,F.leafBasis]
    simp only [inLeaf,show (SaddleShell.placed (F.panel (some i)).t q).2.2 = 0 by simp [SaddleShell.placed,hq],
      zero_mul,add_zero,sub_zero,R]
  have ht := (B.sectionEq i P).trans hl
  have he : (axisFrame i).basis P = radial (F.φ i) R ((axisFrame i).basis P).2.2 :=
    Prod.ext (Prod.mk.inj ht).1 (Prod.ext (Prod.mk.inj ht).2 rfl)
  refine ⟨R,_,?_,he⟩
  apply base_of_start (advance (G.start a))
  rw [start_angles,← B.phase]
  exact he

end FreeNet
