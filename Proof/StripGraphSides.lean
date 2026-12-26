import StripGraphBlade

noncomputable section
namespace FreeNet.Distributed.Twelve.Hinge.Graph
open SaddleShell SaddleShell.ActualFaces SaddleMount GuardChord
open Travel
open scoped Classical
set_option maxHeartbeats 520000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {r : ℝ} {C : Set Point} {L G : Line}

variable {n : ℕ} {I : SingleCut.Instance n} {D : ℝ}
  (Z : Scheme I) (S : Scale I r D)

def swapXY (p : Point) : Point := (p.2.1,p.1,p.2.2)

def flip : Carrier where
  f := ⟨⟨swapXY,swapXY,fun _ => rfl,fun _ => rfl⟩,
    by unfold swapXY;fun_prop,by unfold swapXY;fun_prop⟩
  isom := by
    intro p q
    change sqDist (swapXY p) (swapXY q) = _
    simp [sqDist,swapXY]
    ring

def nominal (R : Rail r) : Line :=
  ⟨R.i,Pair.slope r (Front.tilt R) R.A,R.s*Front.tilt R⟩

theorem shallow (s : Pair.Small r) (R : Rail r) : gentle (nominal R) := by
  have ht : |Front.tilt R| ≤ 2*r^19 := tangent_bound s R.row
  have k : |Front.tilt R*r^10| ≤ 2*r^29 := by
    have h := Pair.abs_prod ht (abs_of_pos (pow_pos s.pos 10)).le
    rwa [show 2*r^19*r^10 = 2*r^29 by ring] at h
  have hc : |1-Front.tilt R*r^10| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp k,s.drop 29 0]
  have sign : |R.s| ≤ 1 := by nlinarith [R.sign,sq_abs R.s,abs_nonneg R.s]
  constructor
  · change |(1-Front.tilt R*r^10)*R.A+Front.tilt R*r^10| ≤ 1
    apply (abs_add_le _ _).trans
    linarith only [Pair.abs_prod hc R.slope,k,s.drop 29 0,s.drop 39 0]
  · change |R.s*Front.tilt R| ≤ 1
    linarith only [Pair.abs_prod sign ht,s.drop 19 0]

def vertices : Blade I → Finset XY :=
  Sum.elim (fun l => ((Z.board S).bladeL l).poly.verts)
    (fun k => ((Z.board S).bladeR k).poly.verts)

theorem matchL (a : Angles I) (l : Row I) (x : XY) :
    (leafAt Z S a (.inl l)).f ((nominal ((Z.board S).row l)).map x) =
    Redirect.folded Z S a (.inl l) x := by
  simp only [Line.map,Line.eval,nominal,Board.left,one_mul]
  rfl

theorem matchR (a : Angles I) (k : Col I) (x : XY) :
    (flip.thenDo (leafAt Z S a (.inr k))).f ((nominal ((Z.board S).col k)).map x) =
    Redirect.folded Z S a (.inr k) x := by
  change (leafAt Z S a (.inr k)).f (swapXY ((nominal ((Z.board S).col k)).map x)) = _
  simp only [swapXY,Line.map,Line.eval,nominal,Board.right,neg_mul,one_mul,← sub_eq_add_neg]
  rfl

theorem mark (a : Angles I) (b : Blade I)
    (cv : Convex ℝ C) (plane : PlanarFace C)
    (near : ∀ x ∈ vertices Z S b, ∃ y ∈ C, gap (Redirect.folded Z S a b x) y ≤ r^142) :
    ∃ f, AffineBlade f ∧
      (∀ x ∈ Front.blade Z S b, f x ∈ relativeInterior C) ∧
      ∀ x, ‖x‖ ≤ GuardChord.reach r → gap (f x) (Redirect.folded Z S a b x) ≤ r^51/2 := by
  rcases b with l|k
  · simp_rw [← matchL] at near ⊢
    exact blade ((Z.board S).bladeL l) cv plane (shallow S.left.toSmall _) _ near
  · simp_rw [← matchR] at near ⊢
    exact blade ((Z.board S).bladeR k) cv plane (shallow S.left.toSmall _) _ near

#print axioms mark
end FreeNet.Distributed.Twelve.Hinge.Graph
end
