import DividerReadGeo
noncomputable section
namespace FreeNet.Distributed.Twelve.Hinge
open SaddleKin SaddleMount SaddleMount.DividerPose DividerTree DividerSpine
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ}
  (Z : Scheme I) (S : Scale I r D)

variable {U : Type} [TopologicalSpace U]

structure Flight (Z : Scheme I) (S : Scale I r D) (U : Type) [TopologicalSpace U] where
  base : Support (groups I) → Placement U
  leaf : Blade I → Placement U
  keeps : ∀ s i, sewn (pivot Z S s i) (base (before s i)) (base (some (s,i)))
  pins : ∀ i, sewn (spindle Z S i) (base (Z.D.mount i)) (leaf i)

namespace Flight
variable {Z S} (F : Flight Z S U)
def root := F.base none
def tipRead (t : U) (i : Blade I) := measured (spindle Z S i) (F.base (Z.D.mount i)) (F.leaf i) t
def jointRead (t : U) (s : Bool) (i : Index I) :=
  measured (pivot Z S s i) (F.base (before s i)) (F.base (some (s,i))) t

def starts (a : Angles I) (t : U) :=
  (∀ i, fits (spindle Z S i) (F.base (Z.D.mount i)) (F.leaf i) t
    ((Front.rig Z S).angles (home I) i)) ∧
  (∀ s i, fits (pivot Z S s i) (F.base (before s i)) (F.base (some (s,i))) t (asSpin a s i))

def apart := ∀ t i j, i ≠ j → ∀ x ∈ interior (Front.blade Z S i), ∀ y ∈ interior (Front.blade Z S j),
  (F.leaf i).f t (coords (material Z S i x)) ≠ (F.leaf j).f t (coords (material Z S j y))

def landed (t : U) :=
  fits (spindle Z S (.inl Z.D.leftHub)) (F.base (Z.D.mount (.inl Z.D.leftHub)))
    (F.leaf (.inl Z.D.leftHub)) t (Front.spin Z S (Front.finish Z S) (.inl Z.D.leftHub))

theorem continuous : Continuous F.tipRead :=
  continuous_pi fun _ => measured_cont _ _ _

variable {a : Angles I} {u : U} (h : F.starts a u)
include h
theorem origin : F.tipRead u = (Front.rig Z S).angles (home I) :=
  funext fun i => (initial _ _ _ (Spin.valid_dial _ _ _) (h.1 i)).1

theorem start_joint (s i) : F.jointRead u s i = asSpin a s i :=
  (initial _ _ _ (valid_spin Z S a s i) (h.2 s i)).1

variable [PreconnectedSpace U]

theorem blade_fits (t : U) (i : Blade I) :
    Spin.valid (spindle Z S i).d (F.tipRead t i) ∧
      fits (spindle Z S i) (F.base (Z.D.mount i)) (F.leaf i) t (F.tipRead t i) :=
  recovered _ _ _ (F.pins i) (Spin.valid_dial _ _ _) (h.1 i) t

theorem joint_fits (t : U) (s : Bool) (i : Index I) :
    Spin.valid (pivot Z S s i).d (F.jointRead t s i) ∧
      fits (pivot Z S s i) (F.base (before s i)) (F.base (some (s,i))) t (F.jointRead t s i) :=
  recovered _ _ _ (F.keeps s i) (valid_spin Z S a s i) (h.2 s i) t

def source (j : ℕ) (p : j < 2*groups I) : Index I := ⟨j/2,by omega⟩
def reading (t : U) (j : ℕ) :=
  if p : j < 2*groups I then F.jointRead t (decide (j%2=1)) (source j p)
  else (a.sn j,1-a.cs j)

def angles (h : F.starts a u) (t : U) : Angles I where
  sn j := (F.reading (a:=a) t j).1
  cs j := 1-(F.reading (a:=a) t j).2
  circle j := by
    unfold reading
    split
    · rename_i p
      have e := (F.joint_fits h t (decide (j%2=1)) (source j p)).1
      unfold Spin.valid at e
      rw [normalized] at e
      linarith only [e]
    dsimp only
    linarith only [a.circle j]

theorem angles_link (t : U) (s : Bool) (i : Index I) :
    asSpin (F.angles h t) s i = F.jointRead t s i := by
  have e : source (mark s i) (mark_lt s i) = i := by
    apply Fin.ext
    cases s <;> simp [source,mark]
    omega
  have f : decide (mark s i%2=1) = s := by
    cases s <;> simp [mark]
  simp only [asSpin,angles,reading,dite_eq_left (mark_lt s i),e,f,sub_sub_cancel,Prod.mk.eta]

theorem angles_start : F.angles h u = a := by
  have e (j) : F.reading (a:=a) u j = (a.sn j,1-a.cs j) := by
    unfold reading
    split
    · rename_i p
      rw [F.start_joint h,asSpin,show mark (decide (j%2=1)) (source j p) = j by
        unfold mark source
        by_cases z : j%2=1 <;> simp [z] <;> omega]
    rfl
  have g : (F.angles h u).sn = a.sn := funext (fun j => congrArg Prod.fst (e j))
  have f : (F.angles h u).cs = a.cs := by
    funext j
    simp only [angles,e,sub_sub_cancel]
  generalize F.angles h u = b at *
  cases a
  cases b
  simp_all only

theorem continuous_angles (j : ℕ) (p : j < 2*groups I) :
    Continuous (fun t => (F.angles h t).sn j) ∧ Continuous (fun t => (F.angles h t).cs j) := by
  have c : Continuous (fun t => F.jointRead t (decide (j%2=1)) (source j p)) :=
    measured_cont _ _ _
  simp only [angles,reading,dite_eq_left p]
  exact ⟨c.fst,continuous_const.sub c.snd⟩

end Flight
end FreeNet.Distributed.Twelve.Hinge
