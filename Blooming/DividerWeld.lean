import DividerCarrier
import DividerSpineFaces
import DividerPoseSafeTurn
noncomputable section
namespace FreeNet.Distributed.Twelve.Hinge
open SaddleKin SaddleMount SaddleMount.DividerPose DividerTree DividerSpine
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ}
  (Z : Scheme I) (S : Scale I r D)

open SaddleShell Real
def axle : Tile I → Axis
  | .inl none => spindle Z S (.inl .s)
  | .inl (some (s,i)) => pivot Z S s i
  | .inr b => spindle Z S b

theorem pivot_aligned (s : Bool) (i : Index I) :
    (Z.swing S s i).origin = (pivot Z S s i).o ∧
    ∃ a, (Z.swing S s i).z = sm a (pivot Z S s i).d := by
  cases s
  · constructor
    · simp [Scheme.swing,Scheme.lineFrame,pivot,axisL,Angles.pL,Lever.pivotL,Side.hinge,leftH,line]
    refine ⟨-1,?_⟩
    simp only [Scheme.swing,Bool.false_eq_true,ite_false,Scheme.lineFrame,pivot,axisL,Angles.pL,
      Lever.pivotL,SaddleKin.normalized,Scheme.norm_axis]
    ext <;> simp only [Side.axis,leftD,sm] <;> ring
  constructor
  · simp [Scheme.swing,Scheme.lineFrame,pivot,axisR,Angles.pR,Lever.pivotR,Side.hinge,rightH,line,sub_eq_add_neg]
  refine ⟨1,?_⟩
  simp only [Scheme.swing,ite_true,Scheme.lineFrame,pivot,axisR,Angles.pR,
    Lever.pivotR,SaddleKin.normalized,Scheme.norm_axis]
  ext <;> simp only [Side.axis,rightD,sm] <;> ring

theorem aligned (j : Tile I) (ne : j ≠ Scheme.root I) :
    (Z.frame S j).origin = (axle Z S j).o ∧ ∃ a, (Z.frame S j).z = sm a (axle Z S j).d := by
  rcases j with (_|⟨s,i⟩)|l|k
  · exact (ne rfl).elim
  · exact pivot_aligned Z S s i
  · refine ⟨?_,⟨_,rfl⟩⟩
    change Front.hinge .left ((Z.board S).row l) 0 = (Front.rig Z S).pinL l
    unfold Front.hinge
    rw [(Front.soundL Z S l).base]
    rfl
  · refine ⟨?_,⟨_,rfl⟩⟩
    change Front.hinge .right ((Z.board S).col k) 0 = (Front.rig Z S).pinR k
    unfold Front.hinge
    rw [(Front.soundR Z S k).base]
    rfl

theorem in_axis {F : SaddleKin.Frame} {L : Axis} {P : Point} (h1 : (F.basis P).1 = 0)
    (h2 : (F.basis P).2.1 = 0) (e : F.origin = L.o ∧ ∃ a, F.z = sm a L.d) :
    ∃ t, L.line t = P := by
  obtain ⟨o,a,d⟩ := e
  let w := (F.basis P).2.2
  have u : F.basis P = Hinge.Z w := Prod.ext h1 (Prod.ext h2 rfl)
  refine ⟨w*a,?_⟩
  calc
    _ = F.basis.symm (Hinge.Z w) := by
      change coords (add L.o (sm (w*a) L.d)) = coords (F.globalize (Hinge.Z w))
      simp only [Frame.globalize,o,d]
      ext <;> simp only [coords,sm,add] <;> ring
    _ = P := by rw [← u,Homeomorph.symm_apply_apply]

theorem ends {i j : Tile I} (e : Z.link i j) :
    ∃ x y, x ≠ y ∧ (axle Z S j).line x ∈ Z.weld S j ∧ (axle Z S j).line y ∈ Z.weld S j := by
  obtain ⟨⟨a,h⟩,⟨b,g⟩⟩ := Z.matched S (Front.finish Z S) e
  have ne : j ≠ Scheme.root I := by
    intro eq
    have t := Z.rank e
    rw [eq] at t
    change _ + 1 = 0 at t
    omega
  let A := Z.planar S i
  have m (u : Bool) : A.corner a u ∈ Z.weld S j := by
    rw [← h]; exact A.corner_mem a u
  have each (u : Bool) : ∃ t, (axle Z S j).line t = A.corner a u := by
    have w := m u
    have v := m u
    rw [← h] at w
    rw [← g] at v
    have p := Matched.contains _ a w
    have q := Matched.contains _ b v
    refine in_axis (F := Z.frame S j) (le_antisymm (Z.child_sign S e q) (Z.parent_sign S e p))
      ?_ (aligned Z S j ne)
    rw [Z.section_height]
    obtain ⟨z,_,eq⟩ := p
    rw [← eq,Z.planar_height]
  obtain ⟨x,hx⟩ := each false
  obtain ⟨y,hy⟩ := each true
  refine ⟨x,y,?_,hx.symm ▸ m _,hy.symm ▸ m _⟩
  intro eq
  subst y
  exact Matched.corner_ne A a (hx.symm.trans hy)

#print axioms ends
end FreeNet.Distributed.Twelve.Hinge
