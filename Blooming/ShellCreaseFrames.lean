import ShellCrease

namespace SaddleShell
noncomputable section
open Set Real Crease

variable {ι : Type*} {H : Ports ι} {μ : ℝ} {F : Family H μ}

namespace Placement
variable (E : Placement)

def readout (P : Point) : Point :=
  let O := E.f (0,0,0)
  (dot3 (sub3 (E.f (1,0,0)) O) (sub3 P O),dot3 (sub3 (E.f (0,1,0)) O) (sub3 P O),
   dot3 (sub3 (E.f (0,0,1)) O) (sub3 P O))

@[simp] theorem readout_f (P : Point) : E.readout (E.f P) = P := by
  simp only [readout,E.polarized]
  simp [sub3,dot3]

@[simp] theorem f_readout (P : Point) : E.f (E.readout P) = P := by
  obtain ⟨Q,rfl⟩ := E.onto P
  rw [E.readout_f]

theorem readout_rigid (P Q : Point) : sqDist (E.readout P) (E.readout Q) = sqDist P Q := by
  rw [← E.rigid,E.f_readout,E.f_readout]

def coordinates : Point ≃ₜ Point where
  toFun := E.readout
  invFun := E.f
  left_inv := E.f_readout
  right_inv := E.readout_f
  continuous_toFun := by unfold readout dot3 sub3; fun_prop
  continuous_invFun := E.cont

end Placement
namespace Side
variable (I : Side)

def fromBridge (P : Point) : Point :=
  (I.a*(P.1+I.h)-I.b*P.2.2,I.b*(P.1+I.h)+I.a*P.2.2,P.2.1)

def bridgeFrame : Point ≃ₜ Point where
  toFun := bridgeCoordinates I
  invFun := I.fromBridge
  left_inv := by
    intro P
    simp only [fromBridge,bridgeCoordinates,excess]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · linear_combination P.1 * I.unit
    · linear_combination P.2.1 * I.unit
  right_inv := by
    intro P
    simp only [fromBridge,bridgeCoordinates,excess]
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · linear_combination (P.1+I.h) * I.unit
    · linear_combination P.2.2 * I.unit
  continuous_toFun := by unfold bridgeCoordinates excess; fun_prop
  continuous_invFun := by unfold fromBridge; fun_prop

theorem bridgeFrame_rigid (P Q : Point) :
    sqDist (I.bridgeFrame P) (I.bridgeFrame Q) = sqDist P Q := by
  change sqDist (bridgeCoordinates I P) (bridgeCoordinates I Q) = _
  simp only [sqDist,bridgeCoordinates,excess]
  linear_combination ((P.1-Q.1)^2+(P.2.1-Q.2.1)^2)*I.unit

def flipFirst : Point ≃ₜ Point where
  toFun P := (-P.1,P.2.1,P.2.2)
  invFun P := (-P.1,P.2.1,P.2.2)
  left_inv := by intro P; simp
  right_inv := by intro P; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def hingeFrame := I.bridgeFrame.trans flipFirst

theorem hingeFrame_rigid (P Q : Point) :
    sqDist (I.hingeFrame P) (I.hingeFrame Q) = sqDist P Q := by
  refine Eq.trans ?_ (I.bridgeFrame_rigid P Q)
  let X := I.bridgeFrame P
  let Y := I.bridgeFrame Q
  change sqDist (-X.1,X.2.1,X.2.2) (-Y.1,Y.2.1,Y.2.2) = sqDist X Y
  simp only [sqDist]; ring

theorem hingeFrame_section (P : Point) :
    ((I.hingeFrame P).1,(I.hingeFrame P).2.1) = sectionAt I P := by
  change (-excess I.a I.b I.h P.1 P.2.1,P.2.2) = _
  simp only [excess,sectionAt,slack,Prod.mk.injEq]
  exact ⟨by ring,trivial⟩

end Side

def Family.canonicalAxes (F : Family H μ) : Axes F where
  basis i := (F.panel none).E.coordinates.trans ((F.panel none).K (F.root i)).hingeFrame
  sectionEq i P := by
    obtain ⟨Q,rfl⟩ := (F.panel none).E.onto P
    rw [F.rootBasis,Homeomorph.trans_apply,Side.hingeFrame_section]
    change sectionAt _ ((F.panel none).E.readout _) = _
    rw [Placement.readout_f]
  isometry i P Q := by
    rw [Homeomorph.trans_apply,Homeomorph.trans_apply,Side.hingeFrame_rigid]
    exact (F.panel none).E.readout_rigid P Q

namespace Cuts
variable (C : Cuts F)

def bridgeFrame := (F.panel none).E.coordinates.trans C.line.bridgeFrame

theorem bridgeFrame_root (P : Point) :
    C.bridgeFrame ((F.panel none).E.f P) = bridgeCoordinates C.line P := by
  change bridgeCoordinates C.line ((F.panel none).E.readout _) = _
  rw [Placement.readout_f]

theorem bridgeFrame_rigid (P Q : Point) :
    sqDist (C.bridgeFrame P) (C.bridgeFrame Q) = sqDist P Q := by
  unfold bridgeFrame
  rw [Homeomorph.trans_apply,Homeomorph.trans_apply,Side.bridgeFrame_rigid]
  exact (F.panel none).E.readout_rigid P Q

theorem bridgeFrame_shared (i : ι) (P : Point) :
    (C.bridgeFrame P).2.1 = (F.proj i P).2 := by
  obtain ⟨Q,rfl⟩ := (F.panel none).E.onto P
  rw [C.bridgeFrame_root,F.rootBasis]
  rfl

def dock (A : Axes F)
    (remote : ∀ i, ∀ P ∈ (F.panel (some i)).front,
      (C.bridgeFrame (A.rotate i 0 0 π P)).1 ≤ -F.η)
    (offset : C.line.shift ∈ Icc (μ^10) ((1+μ^4)*μ^10))
    (others : ∀ j, j ≠ C.bridge → 0 < ((F.panel none).K j).shift →
      ((F.panel none).K j).shift ∈ Icc ((1-μ^4)*μ^10) (μ^10)) :
    Docking A C where
  frame := C.bridgeFrame
  isometry := C.bridgeFrame_rigid
  root := C.bridgeFrame_root
  shared := C.bridgeFrame_shared
  remote := remote
  offset := offset
  others := others

end Cuts
end
end SaddleShell
